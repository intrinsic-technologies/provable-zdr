/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.strcmp
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Sections
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.strcmp

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_31C0 (p : BitVec 64) :
    EngineSpec p [0x31, 0xC0] (fun s => s.RIP = p) (xorR32R32Effect p 2 0 0)
      [] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step p 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact p 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 2 0).facts pre_rip)

private theorem spec_66662E0F1F840000000000 (p : BitVec 64) :
    EngineSpec p [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (fun _ => nopEffect p 11)
      [] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (nop_m_effect_step p [0x66, 0x66, 0x2E] (by kernel_decide) (by kernel_decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (nop_m_effect_exact p [0x66, 0x66, 0x2E] (by kernel_decide) (by kernel_decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((nopEffect_footprint p 11).facts pre_rip)

noncomputable def o_b0_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 0) (xorR32R32Effect (π.pc code 0) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (xorR32R32Effect (π.pc code 0) 2 0 0) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b0_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 0)) (place_strcmp.pc code 0)
      [0x31, 0xC0] (o_b0_0 place_strcmp)
      rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strcmp.pc code 1) := by
  have f0 := (spec_31C0 (place_strcmp.pc code 0)).facts
  have r0 := (spec_31C0 (place_strcmp.pc code 0)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_strcmp.pc code 1) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (fun _ => nopEffect (π.pc code 1) 11) (Reg.operands [] [])) #v[]
    (.nil)

theorem instr_b0_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strcmp.pc code 1)
      [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b0_1 place_strcmp)
      rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strcmp.pc code 2) := by
  have f1 := (spec_66662E0F1F840000000000 (place_strcmp.pc code 1)).facts
  have r1 := (spec_66662E0F1F840000000000 (place_strcmp.pc code 1)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_strcmp.pc code 2) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b0_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 59 :=
  .letOp (n := 58) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (fun _ => nopEffect (π.pc code 2) 11) (Reg.operands [] [])) #v[]
    (.nil)

theorem instr_b0_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strcmp.pc code 2)
      [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b0_2 place_strcmp)
      rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strcmp.pc code 3) := by
  have f2 := (spec_66662E0F1F840000000000 (place_strcmp.pc code 2)).facts
  have r2 := (spec_66662E0F1F840000000000 (place_strcmp.pc code 2)).run cm blockCode
  exact InstrStepOn.ofInside (n := 58) (InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_strcmp.pc code 3) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b0 (π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (fun _ => nopEffect (π.pc code 3) 8) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b0 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_strcmp ctx (ir place_strcmp)) rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strcmp.pc code 3)
      [0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (t_b0 place_strcmp) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_strcmp.pc code 3) (fun s => s.RIP = (place_strcmp.pc code 3)) (fun _ => nopEffect (place_strcmp.pc code 3) 8)
      [] [] [.rip] :=
    ((nopEffect_footprint (place_strcmp.pc code 3) 8).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]) f3
    (fun tsc pf => (StepEffectAt.of_model (nop_m_effect_step (place_strcmp.pc code 3) [] (by kernel_decide) (by kernel_decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (nop_m_effect_exact (place_strcmp.pc code 3) [] (by kernel_decide) (by kernel_decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrLast.ofInside (n := 59) (InstrLastInside.exec (n := 59) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_strcmp.pc code 4)) f3 r3 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 60) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b1_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 4) (movzxR32M8Effect (π.pc code 4) 4 1 (.sib 7 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7, .gpr 0] []) (.reg (.gpr 1))) #v[7, 0]
    (.letOp (n := 56) (.exec (π.pc code 4) (ForAllInputs (DataLoadPre (π.pc code 4) (fun s => AddrMode.addr (.sib 7 (some 0) 0 .none) s ((π.pc code 4) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 4) 4 1 (.sib 7 (some 0) 0 .none)) (Reg.operands [.gpr 7, .gpr 0] [])) #v[7, 0]
    (.nil))

theorem instr_b1_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 1)) (place_strcmp.pc code 4)
      [0x0F, 0xB6, 0x0C, 0x07] (o_b1_0 place_strcmp)
      rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strcmp.pc code 5) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_strcmp.pc code 4) (ForAllInputs (DataLoadPre (place_strcmp.pc code 4) (fun s => AddrMode.addr (.sib 7 (some 0) 0 .none) s ((place_strcmp.pc code 4) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (place_strcmp.pc code 4) 4 1 (.sib 7 (some 0) 0 .none))
      [.gpr 7, .gpr 0] [] [.reg 1, .rip] :=
    ((movzxR32M8Effect_footprint (place_strcmp.pc code 4) 4 1 (.sib 7 (some 0) 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0xB6, 0x0C, 0x07]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movzx_r32_m8_effect_step_data (place_strcmp.pc code 4) 1 (.sib 7 (some 0) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movzx_r32_m8_effect_exact_data (place_strcmp.pc code 4) 1 (.sib 7 (some 0) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_strcmp.pc code 5) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 5) (movzxR32M8Effect (π.pc code 5) 4 2 (.sib 6 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6, .gpr 0] []) (.reg (.gpr 2))) #v[6, 0]
    (.letOp (n := 58) (.exec (π.pc code 5) (ForAllInputs (DataLoadPre (π.pc code 5) (fun s => AddrMode.addr (.sib 6 (some 0) 0 .none) s ((π.pc code 5) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 5) 4 2 (.sib 6 (some 0) 0 .none)) (Reg.operands [.gpr 6, .gpr 0] [])) #v[6, 0]
    (.nil))

theorem instr_b1_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strcmp.pc code 5)
      [0x0F, 0xB6, 0x14, 0x06] (o_b1_1 place_strcmp)
      rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strcmp.pc code 6) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_strcmp.pc code 5) (ForAllInputs (DataLoadPre (place_strcmp.pc code 5) (fun s => AddrMode.addr (.sib 6 (some 0) 0 .none) s ((place_strcmp.pc code 5) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (place_strcmp.pc code 5) 4 2 (.sib 6 (some 0) 0 .none))
      [.gpr 6, .gpr 0] [] [.reg 2, .rip] :=
    ((movzxR32M8Effect_footprint (place_strcmp.pc code 5) 4 2 (.sib 6 (some 0) 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0xB6, 0x14, 0x06]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movzx_r32_m8_effect_step_data (place_strcmp.pc code 5) 2 (.sib 6 (some 0) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movzx_r32_m8_effect_exact_data (place_strcmp.pc code 5) 2 (.sib 6 (some 0) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_strcmp.pc code 6) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b1_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 6) (cmpR8R8Effect (π.pc code 6) 2 1 2) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 2] []) (.flag .ZF)) #v[55, 57]
    (.letOp (n := 60) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (cmpR8R8Effect (π.pc code 6) 2 1 2) (Reg.operands [.gpr 1, .gpr 2] [])) #v[55, 57]
    (.nil))

theorem instr_b1_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strcmp.pc code 6)
      [0x38, 0xD1] (o_b1_2 place_strcmp)
      rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strcmp.pc code 7) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_strcmp.pc code 6) (fun s => s.RIP = (place_strcmp.pc code 6)) (cmpR8R8Effect (place_strcmp.pc code 6) 2 1 2)
      [.gpr 1, .gpr 2] [] [.flags, .rip] :=
    ((cmpR8R8Effect_footprint (place_strcmp.pc code 6) 2 1 2).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x38, 0xD1]) f2
    (fun tsc pf => (StepEffectAt.of_model (cmp_r8_r8_effect_step (place_strcmp.pc code 6) 0xd1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r8_r8_effect_exact (place_strcmp.pc code 6) 0xd1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_strcmp.pc code 7) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b1 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 4, RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))

theorem last_b1 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_strcmp ctx (ir place_strcmp)) rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strcmp.pc code 7)
      [0x75, 0x0C] (t_b1 place_strcmp) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x0C])
    (fun _ => (jcc_rel8_effect_step (place_strcmp.pc code 7) 5 0xc))
    (fun _ => (jcc_rel8_effect_exact (place_strcmp.pc code 7) 5 0xc))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 61) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_strcmp.blockAddr code 4) (fall := place_strcmp.blockAddr code 2) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b2_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 8) (addR64Imm8Effect (π.pc code 8) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (addR64Imm8Effect (π.pc code 8) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b2_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 2)) (place_strcmp.pc code 8)
      [0x48, 0x83, 0xC0, 0x01] (o_b2_0 place_strcmp)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strcmp.pc code 9) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_strcmp.pc code 8) (fun s => s.RIP = (place_strcmp.pc code 8)) (addR64Imm8Effect (place_strcmp.pc code 8) 0 0x1)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((addR64Imm8Effect_footprint (place_strcmp.pc code 8) 0 0x1).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xC0, 0x01]) f0
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step (place_strcmp.pc code 8) 0x48 0xc0 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact (place_strcmp.pc code 8) 0x48 0xc0 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_strcmp.pc code 9) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 9) (testR8R8Effect (π.pc code 9) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[2, 2]
    (.letOp (n := 58) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (testR8R8Effect (π.pc code 9) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.nil))

theorem instr_b2_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strcmp.pc code 9)
      [0x84, 0xD2] (o_b2_1 place_strcmp)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strcmp.pc code 10) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_strcmp.pc code 9) (fun s => s.RIP = (place_strcmp.pc code 9)) (testR8R8Effect (place_strcmp.pc code 9) 2 2 2)
      [.gpr 2, .gpr 2] [] [.flags, .rip] :=
    ((testR8R8Effect_footprint (place_strcmp.pc code 9) 2 2 2).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x84, 0xD2]) f1
    (fun tsc pf => (StepEffectAt.of_model (test_r8_r8_effect_step (place_strcmp.pc code 9) 0xd2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r8_r8_effect_exact (place_strcmp.pc code 9) 0xd2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_strcmp.pc code 10) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b2 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 1, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 3, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b2 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_strcmp ctx (ir place_strcmp)) rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strcmp.pc code 10)
      [0x75, 0xEC] (t_b2 place_strcmp) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0xEC])
    (fun _ => (jcc_rel8_effect_step (place_strcmp.pc code 10) 5 0xec))
    (fun _ => (jcc_rel8_effect_exact (place_strcmp.pc code 10) 5 0xec))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_strcmp.blockAddr code 1) (fall := place_strcmp.blockAddr code 3) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b3_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 11) (xorR32R32Effect (π.pc code 11) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (xorR32R32Effect (π.pc code 11) 2 0 0) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b3_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 3)) (place_strcmp.pc code 11)
      [0x31, 0xC0] (o_b3_0 place_strcmp)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strcmp.pc code 12) := by
  have f0 := (spec_31C0 (place_strcmp.pc code 11)).facts
  have r0 := (spec_31C0 (place_strcmp.pc code 11)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_strcmp.pc code 12) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b3 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 5, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)

theorem last_b3 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_strcmp ctx (ir place_strcmp)) rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strcmp.pc code 12)
      [0xEB, 0x03] (t_b3 place_strcmp) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x03])
    (fun hl => (jmp_rel8_effect_step_data (place_strcmp.pc code 12) 0x3 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_strcmp.pc code 12) 0x3 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_strcmp.blockAddr code 5) (by kernel_rfl) (by kernel_decide)

noncomputable def t_b4 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.out (π.pc code 13) (movzxR32R8Effect (π.pc code 13) 3 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (movzxR32R8Effect (π.pc code 13) 3 0 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

theorem last_b4 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_strcmp ctx (ir place_strcmp)) (entryMap (live 4)) (place_strcmp.pc code 13)
      [0x0F, 0xB6, 0xC1] (t_b4 place_strcmp) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_strcmp.pc code 13) (fun s => s.RIP = (place_strcmp.pc code 13)) (movzxR32R8Effect (place_strcmp.pc code 13) 3 0 1)
      [.gpr 1] [] [.reg 0, .rip] :=
    ((movzxR32R8Effect_footprint (place_strcmp.pc code 13) 3 0 1).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0xB6, 0xC1]) f0
    (fun tsc pf => (StepEffectAt.of_model (movzx_r32_r8_effect_step (place_strcmp.pc code 13) 0xc1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movzx_r32_r8_effect_exact (place_strcmp.pc code 13) 0xc1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 55) (InstrLastInside.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_strcmp.pc code 14)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 57) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b5_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 14) (subR32R32Effect (π.pc code 14) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[0, 2]
    (.letOp (n := 56) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (subR32R32Effect (π.pc code 14) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 2]
    (.nil))

theorem instr_b5_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 5)) (place_strcmp.pc code 14)
      [0x29, 0xD0] (o_b5_0 place_strcmp)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strcmp.pc code 15) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_strcmp.pc code 14) (fun s => s.RIP = (place_strcmp.pc code 14)) (subR32R32Effect (place_strcmp.pc code 14) 2 0 2)
      [.gpr 0, .gpr 2] [] [.reg 0, .flags, .rip] :=
    ((subR32R32Effect_footprint (place_strcmp.pc code 14) 2 0 2).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x29, 0xD0]) f0
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_r32_effect_step (place_strcmp.pc code 14) 0xd0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_r32_effect_exact (place_strcmp.pc code 14) 0xd0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_strcmp.pc code 15) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b5 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 15) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 58) (.out (π.pc code 15) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 15) (ForAllInputs (DataRetPre (π.pc code 15))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))

theorem last_b5 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_strcmp ctx (ir place_strcmp)) rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strcmp.pc code 15)
      [0xC3] (t_b5 place_strcmp) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_strcmp.pc code 15) (ForAllInputs (DataRetPre (place_strcmp.pc code 15))) (retEffect)
      [.gpr 4] [] [.reg 4, .rip] :=
    ((retEffect_footprint (place_strcmp.pc code 15)).facts (ForAllInputs.of_stateOf (DataRetPre.of_stateOf (by lift_reads))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC3]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (ret_effect_step_data (place_strcmp.pc code 15))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (ret_effect_exact_data (place_strcmp.pc code 15))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.target) trivial (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 58) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact VM.InstrLastInside.ret (n := 59) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) f1 r1 (by kernel_decide) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def instrs_b0 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 0)) (π.pc code 0) [0x31, 0xC0] (o_b0_0 π)
    (.cons rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b0_1 π)
    (.cons rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2) [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b0_2 π)
    (.last rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 3) [0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] 1 (t_b0 π))))

theorem instrs_b0_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_strcmp ctx (ir place_strcmp)) blockCode (instrs_b0 place_strcmp) :=
  .cons (instr_b0_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b0 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b0 : ∀ x ∈ codeRange (place_strcmp.blockAddr code 0) (instrs_b0 place_strcmp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xb3a0 32 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_strcmp ctx (ir place_strcmp) 0 (b0 place_strcmp) (instrs_b0 place_strcmp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b0_lockstep cm _, fun x hx => hcode x (code_b0 x hx)⟩

noncomputable def instrs_b1 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 1)) (π.pc code 4) [0x0F, 0xB6, 0x0C, 0x07] (o_b1_0 π)
    (.cons rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 5) [0x0F, 0xB6, 0x14, 0x06] (o_b1_1 π)
    (.cons rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 6) [0x38, 0xD1] (o_b1_2 π)
    (.last rmap%[(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 7) [0x75, 0x0C] 1 (t_b1 π))))

theorem instrs_b1_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_strcmp ctx (ir place_strcmp)) blockCode (instrs_b1 place_strcmp) :=
  .cons (instr_b1_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b1_2 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b1 cm blockCode) (List.cons_ne_nil _ _))))

theorem code_b1 : ∀ x ∈ codeRange (place_strcmp.blockAddr code 1) (instrs_b1 place_strcmp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xb3c0 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_strcmp ctx (ir place_strcmp) 1 (b1 place_strcmp) (instrs_b1 place_strcmp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b1_lockstep cm _, fun x hx => hcode x (code_b1 x hx)⟩

noncomputable def instrs_b2 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 2)) (π.pc code 8) [0x48, 0x83, 0xC0, 0x01] (o_b2_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 9) [0x84, 0xD2] (o_b2_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 10) [0x75, 0xEC] 1 (t_b2 π)))

theorem instrs_b2_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_strcmp ctx (ir place_strcmp)) blockCode (instrs_b2 place_strcmp) :=
  .cons (instr_b2_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b2 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b2 : ∀ x ∈ codeRange (place_strcmp.blockAddr code 2) (instrs_b2 place_strcmp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xb3cc 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_strcmp ctx (ir place_strcmp) 2 (b2 place_strcmp) (instrs_b2 place_strcmp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b2_lockstep cm _, fun x hx => hcode x (code_b2 x hx)⟩

noncomputable def instrs_b3 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 3)) (π.pc code 11) [0x31, 0xC0] (o_b3_0 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 12) [0xEB, 0x03] 1 (t_b3 π))

theorem instrs_b3_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_strcmp ctx (ir place_strcmp)) blockCode (instrs_b3 place_strcmp) :=
  .cons (instr_b3_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b3 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b3 : ∀ x ∈ codeRange (place_strcmp.blockAddr code 3) (instrs_b3 place_strcmp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xb3d4 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_strcmp ctx (ir place_strcmp) 3 (b3 place_strcmp) (instrs_b3 place_strcmp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b3_lockstep cm _, fun x hx => hcode x (code_b3 x hx)⟩

noncomputable def instrs_b4 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 4)) (π.pc code 13) [0x0F, 0xB6, 0xC1] 1 (t_b4 π)

theorem instrs_b4_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_strcmp ctx (ir place_strcmp)) blockCode (instrs_b4 place_strcmp) :=
  .last (last_b4 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b4 : ∀ x ∈ codeRange (place_strcmp.blockAddr code 4) (instrs_b4 place_strcmp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xb3d8 3 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_strcmp ctx (ir place_strcmp) 4 (b4 place_strcmp) (instrs_b4 place_strcmp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b4_lockstep cm _, fun x hx => hcode x (code_b4 x hx)⟩

noncomputable def instrs_b5 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 5)) (π.pc code 14) [0x29, 0xD0] (o_b5_0 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 15) [0xC3] 1 (t_b5 π))

theorem instrs_b5_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_strcmp ctx (ir place_strcmp)) blockCode (instrs_b5 place_strcmp) :=
  .cons (instr_b5_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b5 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b5 : ∀ x ∈ codeRange (place_strcmp.blockAddr code 5) (instrs_b5 place_strcmp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xb3db 3 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_strcmp ctx (ir place_strcmp) 5 (b5 place_strcmp) (instrs_b5 place_strcmp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b5_lockstep cm _, fun x hx => hcode x (code_b5 x hx)⟩

noncomputable def instrs_from5 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  [instrs_b5 place_strcmp]

theorem blocks_from5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_strcmp ctx (ir place_strcmp) 5 instrs_from5 :=
  .cons (by kernel_rfl) (block_b5 cm hcode) (.nil (blocks_past place_strcmp))

noncomputable def instrs_from4 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b4 place_strcmp :: instrs_from5

theorem blocks_from4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_strcmp ctx (ir place_strcmp) 4 instrs_from4 :=
  .cons (by kernel_rfl) (block_b4 cm hcode) (blocks_from5 cm hcode)

noncomputable def instrs_from3 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b3 place_strcmp :: instrs_from4

theorem blocks_from3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_strcmp ctx (ir place_strcmp) 3 instrs_from3 :=
  .cons (by kernel_rfl) (block_b3 cm hcode) (blocks_from4 cm hcode)

noncomputable def instrs_from2 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b2 place_strcmp :: instrs_from3

theorem blocks_from2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_strcmp ctx (ir place_strcmp) 2 instrs_from2 :=
  .cons (by kernel_rfl) (block_b2 cm hcode) (blocks_from3 cm hcode)

noncomputable def instrs_from1 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b1 place_strcmp :: instrs_from2

theorem blocks_from1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_strcmp ctx (ir place_strcmp) 1 instrs_from1 :=
  .cons (by kernel_rfl) (block_b1 cm hcode) (blocks_from2 cm hcode)

noncomputable def instrs_from0 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b0 place_strcmp :: instrs_from1

theorem blocks_from0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_strcmp ctx (ir place_strcmp) 0 instrs_from0 :=
  .cons (by kernel_rfl) (block_b0 cm hcode) (blocks_from1 cm hcode)

noncomputable def funcInstrs (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs engineMachine cm code place_strcmp ctx (ir place_strcmp) :=
  .ofBlocks (blocks_from0 cm hcode) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.strcmp
