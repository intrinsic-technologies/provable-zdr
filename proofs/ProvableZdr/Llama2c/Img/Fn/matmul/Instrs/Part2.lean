/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.matmul
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Addss
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cvtsi2ss
import X86Proofs.Lift.Generated.Footprints.Cwd
import X86Proofs.Lift.Generated.Footprints.Idiv
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movd
import X86Proofs.Lift.Generated.Footprints.Movdqa
import X86Proofs.Lift.Generated.Footprints.Movdqu
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Movsx
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Mulss
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Paddd
import X86Proofs.Lift.Generated.Footprints.Pcmpgtb
import X86Proofs.Lift.Generated.Footprints.Pcmpgtw
import X86Proofs.Lift.Generated.Footprints.Pmaddwd
import X86Proofs.Lift.Generated.Footprints.Pmullw
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Pshufd
import X86Proofs.Lift.Generated.Footprints.Psrldq
import X86Proofs.Lift.Generated.Footprints.Psrlq
import X86Proofs.Lift.Generated.Footprints.Punpckhbw
import X86Proofs.Lift.Generated.Footprints.Punpcklbw
import X86Proofs.Lift.Generated.Footprints.Punpcklwd
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Sections
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.matmul

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_660F6FD8 (p : BitVec 64) :
    EngineSpec p [0x66, 0x0F, 0x6F, 0xD8] (fun s => s.RIP = p) (movdqaXmmXmmEffect p 4 3 0)
      [.xmm 0] [] [.xmm 3, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0xD8]) ?f
    (fun tsc pf => (StepEffectAt.of_sse2 (movdqa_xmm_xmm_effect_step p 0xd8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movdqa_xmm_xmm_effect_exact p 0xd8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movdqaXmmXmmEffect_footprint p 4 3 0).facts pre_rip)

private theorem spec_660FFEC8 (p : BitVec 64) :
    EngineSpec p [0x66, 0x0F, 0xFE, 0xC8] (fun s => s.RIP = p) (padddXmmXmmEffect p 4 1 0)
      [.xmm 1, .xmm 0] [] [.xmm 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xFE, 0xC8]) ?f
    (fun tsc pf => (StepEffectAt.of_sse2 (paddd_xmm_xmm_effect_step p 0xc8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (paddd_xmm_xmm_effect_exact p 0xc8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((padddXmmXmmEffect_footprint p 4 1 0).facts pre_rip)

private theorem spec_660FFECB (p : BitVec 64) :
    EngineSpec p [0x66, 0x0F, 0xFE, 0xCB] (fun s => s.RIP = p) (padddXmmXmmEffect p 4 1 3)
      [.xmm 1, .xmm 3] [] [.xmm 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xFE, 0xCB]) ?f
    (fun tsc pf => (StepEffectAt.of_sse2 (paddd_xmm_xmm_effect_step p 0xcb (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (paddd_xmm_xmm_effect_exact p 0xcb (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((padddXmmXmmEffect_footprint p 4 1 3).facts pre_rip)

private theorem spec_660F6FC1 (p : BitVec 64) :
    EngineSpec p [0x66, 0x0F, 0x6F, 0xC1] (fun s => s.RIP = p) (movdqaXmmXmmEffect p 4 0 1)
      [.xmm 1] [] [.xmm 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0xC1]) ?f
    (fun tsc pf => (StepEffectAt.of_sse2 (movdqa_xmm_xmm_effect_step p 0xc1 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movdqa_xmm_xmm_effect_exact p 0xc1 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movdqaXmmXmmEffect_footprint p 4 0 1).facts pre_rip)

private theorem spec_4D01D1 (p : BitVec 64) :
    EngineSpec p [0x4D, 0x01, 0xD1] (fun s => s.RIP = p) (addR64R64Effect p 9 10)
      [.gpr 9, .gpr 10] [] [.reg 9, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x01, 0xD1]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step p 0x4d 0xd1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact p 0x4d 0xd1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR64R64Effect_footprint p 9 10).facts pre_rip)

private theorem spec_660F70C04E (p : BitVec 64) :
    EngineSpec p [0x66, 0x0F, 0x70, 0xC0, 0x4E] (fun s => s.RIP = p) (pshufdXmmXmmImm8Effect p 5 0 0 0x4e)
      [.xmm 0] [] [.xmm 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x70, 0xC0, 0x4E]) ?f
    (fun tsc pf => (StepEffectAt.of_sse2 (pshufd_xmm_xmm_imm8_effect_step p 0xc0 (by kernel_decide) 0x4e) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pshufd_xmm_xmm_imm8_effect_exact p 0xc0 (by kernel_decide) 0x4e) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((pshufdXmmXmmImm8Effect_footprint p 5 0 0 0x4e).facts pre_rip)

private theorem spec_448D0C17 (p : BitVec 64) :
    EngineSpec p [0x44, 0x8D, 0x0C, 0x17] (fun s => s.RIP = p) (leaR32Effect p 4 9 (.sib 7 (some 2) 0 .none))
      [.gpr 7, .gpr 2] [] [.reg 9, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8D, 0x0C, 0x17]) ?f
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step p 0x44 (by kernel_decide) 1 (.sib 7 (some 2) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact p 0x44 (by kernel_decide) 1 (.sib 7 (some 2) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((leaR32Effect_footprint p 4 9 (.sib 7 (some 2) 0 .none)).facts pre_rip)

private theorem spec_4D63C9 (p : BitVec 64) :
    EngineSpec p [0x4D, 0x63, 0xC9] (fun s => s.RIP = p) (movsxdR64R32Effect p 3 9 9)
      [.gpr 9] [] [.reg 9, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x63, 0xC9]) ?f
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step p 0x4d (by kernel_decide) 0xc9 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact p 0x4d (by kernel_decide) 0xc9 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movsxdR64R32Effect_footprint p 3 9 9).facts pre_rip)

noncomputable def o_b10_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 80) (pcmpgtbXmmXmmEffect (π.pc code 80) 5 5 11) (EffectPart.reads (.reg (.xmm 5)) [.xmm 5, .xmm 11] []) (.reg (.xmm 5))) #v[61, 57]
    (.letOp (n := 68) (.exec (π.pc code 80) (fun s => s.RIP = (π.pc code 80)) (pcmpgtbXmmXmmEffect (π.pc code 80) 5 5 11) (Reg.operands [.xmm 5, .xmm 11] [])) #v[61, 57]
    (.nil))

theorem instr_b10_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (28, 61), (29, 65), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 80)
      [0x66, 0x41, 0x0F, 0x64, 0xEB] (o_b10_6 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (28, 67), (29, 65), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 81) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 80) (fun s => s.RIP = (place_matmul.pc code 80)) (pcmpgtbXmmXmmEffect (place_matmul.pc code 80) 5 5 11)
      [.xmm 5, .xmm 11] [] [.xmm 5, .rip] :=
    ((pcmpgtbXmmXmmEffect_footprint (place_matmul.pc code 80) 5 5 11).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x41, 0x0F, 0x64, 0xEB]) f6
    (fun tsc pf => (StepEffectAt.of_sse2 (pcmpgtb_xmm_xmm_rex_effect_step (place_matmul.pc code 80) 0x41 (by kernel_decide) 0xeb (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pcmpgtb_xmm_xmm_rex_effect_exact (place_matmul.pc code 80) 0x41 (by kernel_decide) 0xeb (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.xmm 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (28, 67), (29, 65), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 81) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 81) (movdqaXmmXmmEffect (π.pc code 81) 4 3 0) (EffectPart.reads (.reg (.xmm 3)) [.xmm 0] []) (.reg (.xmm 3))) #v[55]
    (.letOp (n := 70) (.exec (π.pc code 81) (fun s => s.RIP = (π.pc code 81)) (movdqaXmmXmmEffect (π.pc code 81) 4 3 0) (Reg.operands [.xmm 0] [])) #v[55]
    (.nil))

theorem instr_b10_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (28, 67), (29, 65), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 81)
      [0x66, 0x0F, 0x6F, 0xD8] (o_b10_7 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 69), (28, 67), (29, 65), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 82) := by
  have f7 := (spec_660F6FD8 (place_matmul.pc code 81)).facts
  have r7 := (spec_660F6FD8 (place_matmul.pc code 81)).run cm blockCode
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.xmm 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 0), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 69), (28, 67), (29, 65), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 82) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 82) (movdqaXmmXmmEffect (π.pc code 82) 5 4 11) (EffectPart.reads (.reg (.xmm 4)) [.xmm 11] []) (.reg (.xmm 4))) #v[57]
    (.letOp (n := 72) (.exec (π.pc code 82) (fun s => s.RIP = (π.pc code 82)) (movdqaXmmXmmEffect (π.pc code 82) 5 4 11) (Reg.operands [.xmm 11] [])) #v[57]
    (.nil))

theorem instr_b10_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 69), (28, 67), (29, 65), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 82)
      [0x66, 0x41, 0x0F, 0x6F, 0xE3] (o_b10_8 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 69), (27, 71), (28, 67), (29, 65), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 83) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 82) (fun s => s.RIP = (place_matmul.pc code 82)) (movdqaXmmXmmEffect (place_matmul.pc code 82) 5 4 11)
      [.xmm 11] [] [.xmm 4, .rip] :=
    ((movdqaXmmXmmEffect_footprint (place_matmul.pc code 82) 5 4 11).facts pre_rip)
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x41, 0x0F, 0x6F, 0xE3]) f8
    (fun tsc pf => (StepEffectAt.of_sse2 (movdqa_xmm_xmm_rex_effect_step (place_matmul.pc code 82) 0x41 (by kernel_decide) 0xe3 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movdqa_xmm_xmm_rex_effect_exact (place_matmul.pc code 82) 0x41 (by kernel_decide) 0xe3 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 0), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 69), (27, 71), (28, 67), (29, 65), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 83) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b10 (π : Placement) : Body LinuxUser.KernelData 73 :=
  .letOp (n := 73) (.out (π.pc code 83) (punpcklbwXmmXmmEffect (π.pc code 83) 4 3 6) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .xmm 6] []) (.reg (.xmm 3))) #v[69, 65]
    (.letOp (n := 74) (.exec (π.pc code 83) (fun s => s.RIP = (π.pc code 83)) (punpcklbwXmmXmmEffect (π.pc code 83) 4 3 6) (Reg.operands [.xmm 3, .xmm 6] [])) #v[69, 65]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 73), (27, 71), (28, 67), (29, 65), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩)))

theorem last_b10 (cm blockCode : CodeMap) :
    InstrLast (n := 73) engineMachine cm blockCode (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) rmap%[(0, 0), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 69), (27, 71), (28, 67), (29, 65), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 83)
      [0x66, 0x0F, 0x60, 0xDE] (t_b10 place_matmul) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 83) (fun s => s.RIP = (place_matmul.pc code 83)) (punpcklbwXmmXmmEffect (place_matmul.pc code 83) 4 3 6)
      [.xmm 3, .xmm 6] [] [.xmm 3, .rip] :=
    ((punpcklbwXmmXmmEffect_footprint (place_matmul.pc code 83) 4 3 6).facts pre_rip)
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x60, 0xDE]) f9
    (fun tsc pf => (StepEffectAt.of_sse2 (punpcklbw_xmm_xmm_effect_step (place_matmul.pc code 83) 0xde (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (punpcklbw_xmm_xmm_effect_exact (place_matmul.pc code 83) 0xde (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 73) (InstrLastInside.out (n := 73) f9 (.reg (.xmm 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 74) (ρ' := rmap%[(0, 0), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 73), (27, 71), (28, 67), (29, 65), (30, 30), (31, 31), (32, 32), (34, 57), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_matmul.pc code 84)) f9 r9 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 75) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b11_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 84) (punpckhbwXmmXmmEffect (π.pc code 84) 4 0 6) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 6] []) (.reg (.xmm 0))) #v[23, 29]
    (.letOp (n := 56) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (punpckhbwXmmXmmEffect (π.pc code 84) 4 0 6) (Reg.operands [.xmm 0, .xmm 6] [])) #v[23, 29]
    (.nil))

theorem instr_b11_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 11)) (place_matmul.pc code 84)
      [0x66, 0x0F, 0x68, 0xC6] (o_b11_0 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 85) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 84) (fun s => s.RIP = (place_matmul.pc code 84)) (punpckhbwXmmXmmEffect (place_matmul.pc code 84) 4 0 6)
      [.xmm 0, .xmm 6] [] [.xmm 0, .rip] :=
    ((punpckhbwXmmXmmEffect_footprint (place_matmul.pc code 84) 4 0 6).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x68, 0xC6]) f0
    (fun tsc pf => (StepEffectAt.of_sse2 (punpckhbw_xmm_xmm_effect_step (place_matmul.pc code 84) 0xc6 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (punpckhbw_xmm_xmm_effect_exact (place_matmul.pc code 84) 0xc6 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 85) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b11_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 85) (movdqaXmmXmmEffect (π.pc code 85) 5 6 11) (EffectPart.reads (.reg (.xmm 6)) [.xmm 11] []) (.reg (.xmm 6))) #v[34]
    (.letOp (n := 58) (.exec (π.pc code 85) (fun s => s.RIP = (π.pc code 85)) (movdqaXmmXmmEffect (π.pc code 85) 5 6 11) (Reg.operands [.xmm 11] [])) #v[34]
    (.nil))

theorem instr_b11_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 85)
      [0x66, 0x41, 0x0F, 0x6F, 0xF3] (o_b11_1 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 86) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 85) (fun s => s.RIP = (place_matmul.pc code 85)) (movdqaXmmXmmEffect (place_matmul.pc code 85) 5 6 11)
      [.xmm 11] [] [.xmm 6, .rip] :=
    ((movdqaXmmXmmEffect_footprint (place_matmul.pc code 85) 5 6 11).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x41, 0x0F, 0x6F, 0xF3]) f1
    (fun tsc pf => (StepEffectAt.of_sse2 (movdqa_xmm_xmm_rex_effect_step (place_matmul.pc code 85) 0x41 (by kernel_decide) 0xf3 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movdqa_xmm_xmm_rex_effect_exact (place_matmul.pc code 85) 0x41 (by kernel_decide) 0xf3 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.xmm 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 86) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b11_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 86) (punpckhbwXmmXmmEffect (π.pc code 86) 4 6 5) (EffectPart.reads (.reg (.xmm 6)) [.xmm 6, .xmm 5] []) (.reg (.xmm 6))) #v[57, 28]
    (.letOp (n := 60) (.exec (π.pc code 86) (fun s => s.RIP = (π.pc code 86)) (punpckhbwXmmXmmEffect (π.pc code 86) 4 6 5) (Reg.operands [.xmm 6, .xmm 5] [])) #v[57, 28]
    (.nil))

theorem instr_b11_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 86)
      [0x66, 0x0F, 0x68, 0xF5] (o_b11_2 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 87) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 86) (fun s => s.RIP = (place_matmul.pc code 86)) (punpckhbwXmmXmmEffect (place_matmul.pc code 86) 4 6 5)
      [.xmm 6, .xmm 5] [] [.xmm 6, .rip] :=
    ((punpckhbwXmmXmmEffect_footprint (place_matmul.pc code 86) 4 6 5).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x68, 0xF5]) f2
    (fun tsc pf => (StepEffectAt.of_sse2 (punpckhbw_xmm_xmm_effect_step (place_matmul.pc code 86) 0xf5 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (punpckhbw_xmm_xmm_effect_exact (place_matmul.pc code 86) 0xf5 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.xmm 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 87) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b11_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 87) (punpcklbwXmmXmmEffect (π.pc code 87) 4 4 5) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 5] []) (.reg (.xmm 4))) #v[27, 28]
    (.letOp (n := 62) (.exec (π.pc code 87) (fun s => s.RIP = (π.pc code 87)) (punpcklbwXmmXmmEffect (π.pc code 87) 4 4 5) (Reg.operands [.xmm 4, .xmm 5] [])) #v[27, 28]
    (.nil))

theorem instr_b11_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 87)
      [0x66, 0x0F, 0x60, 0xE5] (o_b11_3 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 88) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 87) (fun s => s.RIP = (place_matmul.pc code 87)) (punpcklbwXmmXmmEffect (place_matmul.pc code 87) 4 4 5)
      [.xmm 4, .xmm 5] [] [.xmm 4, .rip] :=
    ((punpcklbwXmmXmmEffect_footprint (place_matmul.pc code 87) 4 4 5).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x60, 0xE5]) f3
    (fun tsc pf => (StepEffectAt.of_sse2 (punpcklbw_xmm_xmm_effect_step (place_matmul.pc code 87) 0xe5 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (punpcklbw_xmm_xmm_effect_exact (place_matmul.pc code 87) 0xe5 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 88) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b11_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 88) (pmaddwdXmmXmmEffect (π.pc code 88) 4 0 6) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 6] []) (.reg (.xmm 0))) #v[55, 59]
    (.letOp (n := 64) (.exec (π.pc code 88) (fun s => s.RIP = (π.pc code 88)) (pmaddwdXmmXmmEffect (π.pc code 88) 4 0 6) (Reg.operands [.xmm 0, .xmm 6] [])) #v[55, 59]
    (.nil))

theorem instr_b11_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 88)
      [0x66, 0x0F, 0xF5, 0xC6] (o_b11_4 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 89) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 88) (fun s => s.RIP = (place_matmul.pc code 88)) (pmaddwdXmmXmmEffect (place_matmul.pc code 88) 4 0 6)
      [.xmm 0, .xmm 6] [] [.xmm 0, .rip] :=
    ((pmaddwdXmmXmmEffect_footprint (place_matmul.pc code 88) 4 0 6).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xF5, 0xC6]) f4
    (fun tsc pf => (StepEffectAt.of_sse2 (pmaddwd_xmm_xmm_effect_step (place_matmul.pc code 88) 0xc6 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pmaddwd_xmm_xmm_effect_exact (place_matmul.pc code 88) 0xc6 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 89) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b11_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 89) (pmaddwdXmmXmmEffect (π.pc code 89) 4 3 4) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .xmm 4] []) (.reg (.xmm 3))) #v[26, 61]
    (.letOp (n := 66) (.exec (π.pc code 89) (fun s => s.RIP = (π.pc code 89)) (pmaddwdXmmXmmEffect (π.pc code 89) 4 3 4) (Reg.operands [.xmm 3, .xmm 4] [])) #v[26, 61]
    (.nil))

theorem instr_b11_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 89)
      [0x66, 0x0F, 0xF5, 0xDC] (o_b11_5 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 24), (25, 25), (26, 65), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 90) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 89) (fun s => s.RIP = (place_matmul.pc code 89)) (pmaddwdXmmXmmEffect (place_matmul.pc code 89) 4 3 4)
      [.xmm 3, .xmm 4] [] [.xmm 3, .rip] :=
    ((pmaddwdXmmXmmEffect_footprint (place_matmul.pc code 89) 4 3 4).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xF5, 0xDC]) f5
    (fun tsc pf => (StepEffectAt.of_sse2 (pmaddwd_xmm_xmm_effect_step (place_matmul.pc code 89) 0xdc (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pmaddwd_xmm_xmm_effect_exact (place_matmul.pc code 89) 0xdc (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.xmm 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 24), (25, 25), (26, 65), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 90) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b11_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 90) (padddXmmXmmEffect (π.pc code 90) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0] []) (.reg (.xmm 1))) #v[24, 63]
    (.letOp (n := 68) (.exec (π.pc code 90) (fun s => s.RIP = (π.pc code 90)) (padddXmmXmmEffect (π.pc code 90) 4 1 0) (Reg.operands [.xmm 1, .xmm 0] [])) #v[24, 63]
    (.nil))

theorem instr_b11_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 24), (25, 25), (26, 65), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 90)
      [0x66, 0x0F, 0xFE, 0xC8] (o_b11_6 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 67), (25, 25), (26, 65), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 91) := by
  have f6 := (spec_660FFEC8 (place_matmul.pc code 90)).facts
  have r6 := (spec_660FFEC8 (place_matmul.pc code 90)).run cm blockCode
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 67), (25, 25), (26, 65), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 91) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b11_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 91) (padddXmmXmmEffect (π.pc code 91) 4 1 3) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 3] []) (.reg (.xmm 1))) #v[67, 65]
    (.letOp (n := 70) (.exec (π.pc code 91) (fun s => s.RIP = (π.pc code 91)) (padddXmmXmmEffect (π.pc code 91) 4 1 3) (Reg.operands [.xmm 1, .xmm 3] [])) #v[67, 65]
    (.nil))

theorem instr_b11_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 67), (25, 25), (26, 65), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 91)
      [0x66, 0x0F, 0xFE, 0xCB] (o_b11_7 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 69), (25, 25), (26, 65), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 92) := by
  have f7 := (spec_660FFECB (place_matmul.pc code 91)).facts
  have r7 := (spec_660FFECB (place_matmul.pc code 91)).run cm blockCode
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 69), (25, 25), (26, 65), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 92) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b11_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 92) (cmpR64R64Effect (π.pc code 92) 8 2) (EffectPart.reads (.flag .ZF) [.gpr 8, .gpr 2] []) (.flag .ZF)) #v[8, 2]
    (.letOp (n := 72) (.exec (π.pc code 92) (fun s => s.RIP = (π.pc code 92)) (cmpR64R64Effect (π.pc code 92) 8 2) (Reg.operands [.gpr 8, .gpr 2] [])) #v[8, 2]
    (.nil))

theorem instr_b11_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 69), (25, 25), (26, 65), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 92)
      [0x49, 0x39, 0xD0] (o_b11_8 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 71), (22, 22), (23, 63), (24, 69), (25, 25), (26, 65), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 93) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 92) (fun s => s.RIP = (place_matmul.pc code 92)) (cmpR64R64Effect (place_matmul.pc code 92) 8 2)
      [.gpr 8, .gpr 2] [] [.flags, .rip] :=
    ((cmpR64R64Effect_footprint (place_matmul.pc code 92) 8 2).facts pre_rip)
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x39, 0xD0]) f8
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step (place_matmul.pc code 92) 0x49 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact (place_matmul.pc code 92) 0x49 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 71), (22, 22), (23, 63), (24, 69), (25, 25), (26, 65), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 93) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b11 (_π : Placement) : Body LinuxUser.KernelData 73 :=
  .letOp (n := 73) (.pure (condOp 5)) #v[71]
    (.terminate (.condBr (Fin.last 73) ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 71), (22, 22), (23, 63), (24, 69), (25, 25), (26, 65), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩ ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 71), (22, 22), (23, 63), (24, 69), (25, 25), (26, 65), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩))

theorem last_b11 (cm blockCode : CodeMap) :
    InstrLast (n := 73) engineMachine cm blockCode (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 71), (22, 22), (23, 63), (24, 69), (25, 25), (26, 65), (27, 61), (28, 28), (29, 59), (30, 30), (31, 31), (32, 32), (34, 34), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 93)
      [0x75, 0xAD] (t_b11 place_matmul) := by
  have r9 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0xAD])
    (fun _ => (jcc_rel8_effect_step (place_matmul.pc code 93) 5 0xad))
    (fun _ => (jcc_rel8_effect_exact (place_matmul.pc code 93) 5 0xad))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 73) r9 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_matmul.blockAddr code 10) (fall := place_matmul.blockAddr code 12) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b12_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 94) (movdqaXmmXmmEffect (π.pc code 94) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[24]
    (.letOp (n := 56) (.exec (π.pc code 94) (fun s => s.RIP = (π.pc code 94)) (movdqaXmmXmmEffect (π.pc code 94) 4 0 1) (Reg.operands [.xmm 1] [])) #v[24]
    (.nil))

theorem instr_b12_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 12)) (place_matmul.pc code 94)
      [0x66, 0x0F, 0x6F, 0xC1] (o_b12_0 place_matmul)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 95) := by
  have f0 := (spec_660F6FC1 (place_matmul.pc code 94)).facts
  have r0 := (spec_660F6FC1 (place_matmul.pc code 94)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 95) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 95) (movR32R32Effect (π.pc code 95) 2 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 95) (fun s => s.RIP = (π.pc code 95)) (movR32R32Effect (π.pc code 95) 2 2 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b12_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 95)
      [0x89, 0xF2] (o_b12_1 place_matmul)
      rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 96) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 95) (fun s => s.RIP = (place_matmul.pc code 95)) (movR32R32Effect (place_matmul.pc code 95) 2 2 6)
      [.gpr 6] [] [.reg 2, .rip] :=
    ((movR32R32Effect_footprint (place_matmul.pc code 95) 2 2 6).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xF2]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place_matmul.pc code 95) 0xf2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place_matmul.pc code 95) 0xf2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 96) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 96) (psrldqXmmImm8Effect (π.pc code 96) 5 0 0x8) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 96) (fun s => s.RIP = (π.pc code 96)) (psrldqXmmImm8Effect (π.pc code 96) 5 0 0x8) (Reg.operands [.xmm 0] [])) #v[55]
    (.nil))

theorem instr_b12_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 96)
      [0x66, 0x0F, 0x73, 0xD8, 0x08] (o_b12_2 place_matmul)
      rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 59), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 97) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 96) (fun s => s.RIP = (place_matmul.pc code 96)) (psrldqXmmImm8Effect (place_matmul.pc code 96) 5 0 0x8)
      [.xmm 0] [] [.xmm 0, .rip] :=
    ((psrldqXmmImm8Effect_footprint (place_matmul.pc code 96) 5 0 0x8).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x73, 0xD8, 0x08]) f2
    (fun tsc pf => (StepEffectAt.of_sse2 (psrldq_xmm_imm8_effect_step (place_matmul.pc code 96) 0xd8 (by kernel_decide) (by kernel_decide) 0x8) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (psrldq_xmm_imm8_effect_exact (place_matmul.pc code 96) 0xd8 (by kernel_decide) (by kernel_decide) 0x8) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 59), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 97) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 97) (andR32Imm8Effect (π.pc code 97) 3 2 0xf0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 97) (fun s => s.RIP = (π.pc code 97)) (andR32Imm8Effect (π.pc code 97) 3 2 0xf0) (Reg.operands [.gpr 2] [])) #v[57]
    (.nil))

theorem instr_b12_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 59), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 97)
      [0x83, 0xE2, 0xF0] (o_b12_3 place_matmul)
      rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 59), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 98) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 97) (fun s => s.RIP = (place_matmul.pc code 97)) (andR32Imm8Effect (place_matmul.pc code 97) 3 2 0xf0)
      [.gpr 2] [] [.reg 2, .flags, .rip] :=
    ((andR32Imm8Effect_footprint (place_matmul.pc code 97) 3 2 0xf0).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xE2, 0xF0]) f3
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm8_effect_step (place_matmul.pc code 97) 0xe2 0xf0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm8_effect_exact (place_matmul.pc code 97) 0xe2 0xf0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 59), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 98) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 98) (padddXmmXmmEffect (π.pc code 98) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1] []) (.reg (.xmm 0))) #v[59, 24]
    (.letOp (n := 64) (.exec (π.pc code 98) (fun s => s.RIP = (π.pc code 98)) (padddXmmXmmEffect (π.pc code 98) 4 0 1) (Reg.operands [.xmm 0, .xmm 1] [])) #v[59, 24]
    (.nil))

theorem instr_b12_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 59), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 98)
      [0x66, 0x0F, 0xFE, 0xC1] (o_b12_4 place_matmul)
      rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 99) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 98) (fun s => s.RIP = (place_matmul.pc code 98)) (padddXmmXmmEffect (place_matmul.pc code 98) 4 0 1)
      [.xmm 0, .xmm 1] [] [.xmm 0, .rip] :=
    ((padddXmmXmmEffect_footprint (place_matmul.pc code 98) 4 0 1).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xFE, 0xC1]) f4
    (fun tsc pf => (StepEffectAt.of_sse2 (paddd_xmm_xmm_effect_step (place_matmul.pc code 98) 0xc1 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (paddd_xmm_xmm_effect_exact (place_matmul.pc code 98) 0xc1 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 99) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 99) (movR32R32Effect (π.pc code 99) 3 9 2) (EffectPart.reads (.reg (.gpr 9)) [.gpr 2] []) (.reg (.gpr 9))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 99) (fun s => s.RIP = (π.pc code 99)) (movR32R32Effect (π.pc code 99) 3 9 2) (Reg.operands [.gpr 2] [])) #v[61]
    (.nil))

theorem instr_b12_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 99)
      [0x41, 0x89, 0xD1] (o_b12_5 place_matmul)
      rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 100) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 99) (fun s => s.RIP = (place_matmul.pc code 99)) (movR32R32Effect (place_matmul.pc code 99) 3 9 2)
      [.gpr 2] [] [.reg 9, .rip] :=
    ((movR32R32Effect_footprint (place_matmul.pc code 99) 3 9 2).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x89, 0xD1]) f5
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place_matmul.pc code 99) 0x41 0xd1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place_matmul.pc code 99) 0x41 0xd1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 100) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 100) (movdqaXmmXmmEffect (π.pc code 100) 4 3 0) (EffectPart.reads (.reg (.xmm 3)) [.xmm 0] []) (.reg (.xmm 3))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 100) (fun s => s.RIP = (π.pc code 100)) (movdqaXmmXmmEffect (π.pc code 100) 4 3 0) (Reg.operands [.xmm 0] [])) #v[63]
    (.nil))

theorem instr_b12_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 100)
      [0x66, 0x0F, 0x6F, 0xD8] (o_b12_6 place_matmul)
      rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 24), (25, 25), (26, 67), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 101) := by
  have f6 := (spec_660F6FD8 (place_matmul.pc code 100)).facts
  have r6 := (spec_660F6FD8 (place_matmul.pc code 100)).run cm blockCode
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.xmm 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 24), (25, 25), (26, 67), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 101) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 101) (psrldqXmmImm8Effect (π.pc code 101) 5 3 0x4) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3] []) (.reg (.xmm 3))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 101) (fun s => s.RIP = (π.pc code 101)) (psrldqXmmImm8Effect (π.pc code 101) 5 3 0x4) (Reg.operands [.xmm 3] [])) #v[67]
    (.nil))

theorem instr_b12_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 24), (25, 25), (26, 67), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 101)
      [0x66, 0x0F, 0x73, 0xDB, 0x04] (o_b12_7 place_matmul)
      rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 24), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 102) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 101) (fun s => s.RIP = (place_matmul.pc code 101)) (psrldqXmmImm8Effect (place_matmul.pc code 101) 5 3 0x4)
      [.xmm 3] [] [.xmm 3, .rip] :=
    ((psrldqXmmImm8Effect_footprint (place_matmul.pc code 101) 5 3 0x4).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x73, 0xDB, 0x04]) f7
    (fun tsc pf => (StepEffectAt.of_sse2 (psrldq_xmm_imm8_effect_step (place_matmul.pc code 101) 0xdb (by kernel_decide) (by kernel_decide) 0x4) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (psrldq_xmm_imm8_effect_exact (place_matmul.pc code 101) 0xdb (by kernel_decide) (by kernel_decide) 0x4) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.xmm 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 24), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 102) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 102) (padddXmmXmmEffect (π.pc code 102) 4 0 3) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 3] []) (.reg (.xmm 0))) #v[63, 69]
    (.letOp (n := 72) (.exec (π.pc code 102) (fun s => s.RIP = (π.pc code 102)) (padddXmmXmmEffect (π.pc code 102) 4 0 3) (Reg.operands [.xmm 0, .xmm 3] [])) #v[63, 69]
    (.nil))

theorem instr_b12_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 63), (24, 24), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 102)
      [0x66, 0x0F, 0xFE, 0xC3] (o_b12_8 place_matmul)
      rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 71), (24, 24), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 103) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 102) (fun s => s.RIP = (place_matmul.pc code 102)) (padddXmmXmmEffect (place_matmul.pc code 102) 4 0 3)
      [.xmm 0, .xmm 3] [] [.xmm 0, .rip] :=
    ((padddXmmXmmEffect_footprint (place_matmul.pc code 102) 4 0 3).facts pre_rip)
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xFE, 0xC3]) f8
    (fun tsc pf => (StepEffectAt.of_sse2 (paddd_xmm_xmm_effect_step (place_matmul.pc code 102) 0xc3 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (paddd_xmm_xmm_effect_exact (place_matmul.pc code 102) 0xc3 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 71), (24, 24), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 103) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 75 :=
  .letOp (n := 73) (.out (π.pc code 103) (movdR32XmmEffect (π.pc code 103) 4 1 0) (EffectPart.reads (.reg (.gpr 1)) [.xmm 0] []) (.reg (.gpr 1))) #v[71]
    (.letOp (n := 74) (.exec (π.pc code 103) (fun s => s.RIP = (π.pc code 103)) (movdR32XmmEffect (π.pc code 103) 4 1 0) (Reg.operands [.xmm 0] [])) #v[71]
    (.nil))

theorem instr_b12_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 71), (24, 24), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 103)
      [0x66, 0x0F, 0x7E, 0xC1] (o_b12_9 place_matmul)
      rmap%[(0, 0), (1, 73), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 71), (24, 24), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 104) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 103) (fun s => s.RIP = (place_matmul.pc code 103)) (movdR32XmmEffect (place_matmul.pc code 103) 4 1 0)
      [.xmm 0] [] [.reg 1, .rip] :=
    ((movdR32XmmEffect_footprint (place_matmul.pc code 103) 4 1 0).facts pre_rip)
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x7E, 0xC1]) f9
    (fun tsc pf => (StepEffectAt.of_sse2 (movd_r32_xmm_effect_step (place_matmul.pc code 103) 0xc1 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movd_r32_xmm_effect_exact (place_matmul.pc code 103) 0xc1 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f9 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 0), (1, 73), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 71), (24, 24), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 104) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 75 77 :=
  .letOp (n := 75) (.out (π.pc code 104) (movdqaXmmXmmEffect (π.pc code 104) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[24]
    (.letOp (n := 76) (.exec (π.pc code 104) (fun s => s.RIP = (π.pc code 104)) (movdqaXmmXmmEffect (π.pc code 104) 4 0 1) (Reg.operands [.xmm 1] [])) #v[24]
    (.nil))

theorem instr_b12_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 75) engineMachine cm blockCode rmap%[(0, 0), (1, 73), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 71), (24, 24), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 104)
      [0x66, 0x0F, 0x6F, 0xC1] (o_b12_10 place_matmul)
      rmap%[(0, 0), (1, 73), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 75), (24, 24), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 105) := by
  have f10 := (spec_660F6FC1 (place_matmul.pc code 104)).facts
  have r10 := (spec_660F6FC1 (place_matmul.pc code 104)).run cm blockCode
  refine InstrStepOn.ofInside (n := 75) (InstrInsideOn.out (n := 75) f10 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 76) (ρ' := rmap%[(0, 0), (1, 73), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 75), (24, 24), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 105) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_11 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 77 79 :=
  .letOp (n := 77) (.out (π.pc code 105) (psrldqXmmImm8Effect (π.pc code 105) 5 1 0x8) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1] []) (.reg (.xmm 1))) #v[24]
    (.letOp (n := 78) (.exec (π.pc code 105) (fun s => s.RIP = (π.pc code 105)) (psrldqXmmImm8Effect (π.pc code 105) 5 1 0x8) (Reg.operands [.xmm 1] [])) #v[24]
    (.nil))

theorem instr_b12_11 (cm blockCode : CodeMap) :
    InstrStepOn (n := 77) engineMachine cm blockCode rmap%[(0, 0), (1, 73), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 75), (24, 24), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 105)
      [0x66, 0x0F, 0x73, 0xD9, 0x08] (o_b12_11 place_matmul)
      rmap%[(0, 0), (1, 73), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 75), (24, 77), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 106) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 105) (fun s => s.RIP = (place_matmul.pc code 105)) (psrldqXmmImm8Effect (place_matmul.pc code 105) 5 1 0x8)
      [.xmm 1] [] [.xmm 1, .rip] :=
    ((psrldqXmmImm8Effect_footprint (place_matmul.pc code 105) 5 1 0x8).facts pre_rip)
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x73, 0xD9, 0x08]) f11
    (fun tsc pf => (StepEffectAt.of_sse2 (psrldq_xmm_imm8_effect_step (place_matmul.pc code 105) 0xd9 (by kernel_decide) (by kernel_decide) 0x8) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (psrldq_xmm_imm8_effect_exact (place_matmul.pc code 105) 0xd9 (by kernel_decide) (by kernel_decide) 0x8) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 77) (InstrInsideOn.out (n := 77) f11 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 78) (ρ' := rmap%[(0, 0), (1, 73), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 75), (24, 77), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 106) f11 r11 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_12 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 79 81 :=
  .letOp (n := 79) (.out (π.pc code 106) (padddXmmXmmEffect (π.pc code 106) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0] []) (.reg (.xmm 1))) #v[77, 75]
    (.letOp (n := 80) (.exec (π.pc code 106) (fun s => s.RIP = (π.pc code 106)) (padddXmmXmmEffect (π.pc code 106) 4 1 0) (Reg.operands [.xmm 1, .xmm 0] [])) #v[77, 75]
    (.nil))

theorem instr_b12_12 (cm blockCode : CodeMap) :
    InstrStepOn (n := 79) engineMachine cm blockCode rmap%[(0, 0), (1, 73), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 75), (24, 77), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 106)
      [0x66, 0x0F, 0xFE, 0xC8] (o_b12_12 place_matmul)
      rmap%[(0, 0), (1, 73), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 75), (24, 79), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 107) := by
  have f12 := (spec_660FFEC8 (place_matmul.pc code 106)).facts
  have r12 := (spec_660FFEC8 (place_matmul.pc code 106)).run cm blockCode
  refine InstrStepOn.ofInside (n := 79) (InstrInsideOn.out (n := 79) f12 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 80) (ρ' := rmap%[(0, 0), (1, 73), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 75), (24, 79), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 107) f12 r12 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_13 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 81 83 :=
  .letOp (n := 81) (.out (π.pc code 107) (cmpR32R32Effect (π.pc code 107) 2 2 6) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 6] []) (.flag .ZF)) #v[61, 6]
    (.letOp (n := 82) (.exec (π.pc code 107) (fun s => s.RIP = (π.pc code 107)) (cmpR32R32Effect (π.pc code 107) 2 2 6) (Reg.operands [.gpr 2, .gpr 6] [])) #v[61, 6]
    (.nil))

theorem instr_b12_13 (cm blockCode : CodeMap) :
    InstrStepOn (n := 81) engineMachine cm blockCode rmap%[(0, 0), (1, 73), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 75), (24, 79), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 107)
      [0x39, 0xF2] (o_b12_13 place_matmul)
      rmap%[(0, 0), (1, 73), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (19, 81), (22, 22), (23, 75), (24, 79), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 108) := by
  have f13 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 107) (fun s => s.RIP = (place_matmul.pc code 107)) (cmpR32R32Effect (place_matmul.pc code 107) 2 2 6)
      [.gpr 2, .gpr 6] [] [.flags, .rip] :=
    ((cmpR32R32Effect_footprint (place_matmul.pc code 107) 2 2 6).facts pre_rip)
  have r13 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x39, 0xF2]) f13
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_effect_step (place_matmul.pc code 107) 0xf2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_effect_exact (place_matmul.pc code 107) 0xf2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 81) (InstrInsideOn.out (n := 81) f13 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 82) (ρ' := rmap%[(0, 0), (1, 73), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (19, 81), (22, 22), (23, 75), (24, 79), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 108) f13 r13 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b12 (_π : Placement) : Body LinuxUser.KernelData 83 :=
  .letOp (n := 83) (.pure (condOp 4)) #v[81]
    (.terminate (.condBr (Fin.last 83) ⟨.local 24, RegMap.args [(0, 0), (1, 73), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (19, 81), (22, 22), (23, 75), (24, 79), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 84⟩ ⟨.local 13, RegMap.args [(0, 0), (1, 73), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (19, 81), (22, 22), (23, 75), (24, 79), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 84⟩))

theorem last_b12 (cm blockCode : CodeMap) :
    InstrLast (n := 83) engineMachine cm blockCode (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) rmap%[(0, 0), (1, 73), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (19, 81), (22, 22), (23, 75), (24, 79), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 108)
      [0x0F, 0x84, 0xE0, 0x01, 0x00, 0x00] (t_b12 place_matmul) := by
  have r14 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0xE0, 0x01, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_matmul.pc code 108) 4 0x1e0))
    (fun _ => (jcc_rel32_effect_exact (place_matmul.pc code 108) 4 0x1e0))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 83) r14 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_matmul.blockAddr code 24) (fall := place_matmul.blockAddr code 13) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b13_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 109) (movR32R32Effect (π.pc code 109) 3 14 6) (EffectPart.reads (.reg (.gpr 14)) [.gpr 6] []) (.reg (.gpr 14))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 109) (fun s => s.RIP = (π.pc code 109)) (movR32R32Effect (π.pc code 109) 3 14 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b13_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 13)) (place_matmul.pc code 109)
      [0x41, 0x89, 0xF6] (o_b13_0 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 110) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 109) (fun s => s.RIP = (place_matmul.pc code 109)) (movR32R32Effect (place_matmul.pc code 109) 3 14 6)
      [.gpr 6] [] [.reg 14, .rip] :=
    ((movR32R32Effect_footprint (place_matmul.pc code 109) 3 14 6).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x89, 0xF6]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place_matmul.pc code 109) 0x41 0xf6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place_matmul.pc code 109) 0x41 0xf6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 110) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b13_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 110) (subR32R32Effect (π.pc code 110) 3 14 9) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 9] []) (.reg (.gpr 14))) #v[55, 9]
    (.letOp (n := 58) (.exec (π.pc code 110) (fun s => s.RIP = (π.pc code 110)) (subR32R32Effect (π.pc code 110) 3 14 9) (Reg.operands [.gpr 14, .gpr 9] [])) #v[55, 9]
    (.nil))

theorem instr_b13_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 110)
      [0x45, 0x29, 0xCE] (o_b13_1 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 111) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 110) (fun s => s.RIP = (place_matmul.pc code 110)) (subR32R32Effect (place_matmul.pc code 110) 3 14 9)
      [.gpr 14, .gpr 9] [] [.reg 14, .flags, .rip] :=
    ((subR32R32Effect_footprint (place_matmul.pc code 110) 3 14 9).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x29, 0xCE]) f1
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_r32_rex_effect_step (place_matmul.pc code 110) 0x45 0xce (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_r32_rex_effect_exact (place_matmul.pc code 110) 0x45 0xce (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 111) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b13_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 111) (leaR32Effect (π.pc code 111) 4 15 (.base 14 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 14] []) (.reg (.gpr 15))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 111) (fun s => s.RIP = (π.pc code 111)) (leaR32Effect (π.pc code 111) 4 15 (.base 14 (.d8 0xff))) (Reg.operands [.gpr 14] [])) #v[57]
    (.nil))

theorem instr_b13_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 111)
      [0x45, 0x8D, 0x7E, 0xFF] (o_b13_2 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 112) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 111) (fun s => s.RIP = (place_matmul.pc code 111)) (leaR32Effect (place_matmul.pc code 111) 4 15 (.base 14 (.d8 0xff)))
      [.gpr 14] [] [.reg 15, .rip] :=
    ((leaR32Effect_footprint (place_matmul.pc code 111) 4 15 (.base 14 (.d8 0xff))).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x8D, 0x7E, 0xFF]) f2
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place_matmul.pc code 111) 0x45 (by kernel_decide) 7 (.base 14 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place_matmul.pc code 111) 0x45 (by kernel_decide) 7 (.base 14 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 112) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b13_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 64 :=
  .letOp (n := 61) (.out (π.pc code 112) (cmpR32Imm8Effect (π.pc code 112) 4 15 0x6) (EffectPart.reads (.flag .CF) [.gpr 15] []) (.flag .CF)) #v[59]
    (.letOp (n := 62) (.out (π.pc code 112) (cmpR32Imm8Effect (π.pc code 112) 4 15 0x6) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 112) (fun s => s.RIP = (π.pc code 112)) (cmpR32Imm8Effect (π.pc code 112) 4 15 0x6) (Reg.operands [.gpr 15] [])) #v[59]
    (.nil)))

theorem instr_b13_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 112)
      [0x41, 0x83, 0xFF, 0x06] (o_b13_3 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 113) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 112) (fun s => s.RIP = (place_matmul.pc code 112)) (cmpR32Imm8Effect (place_matmul.pc code 112) 4 15 0x6)
      [.gpr 15] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place_matmul.pc code 112) 4 15 0x6).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xFF, 0x06]) f3
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_rex_effect_step (place_matmul.pc code 112) 0x41 0xff 0x6 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_rex_effect_exact (place_matmul.pc code 112) 0x41 0xff 0x6 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.flag .CF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 62) f3 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 113) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b13 (_π : Placement) : Body LinuxUser.KernelData 64 :=
  .letOp (n := 64) (.pure (condOp 6)) #v[61, 62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 17, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 14, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩))

theorem last_b13 (cm blockCode : CodeMap) :
    InstrLast (n := 64) engineMachine cm blockCode (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 113)
      [0x0F, 0x86, 0xBA, 0x00, 0x00, 0x00] (t_b13 place_matmul) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x86, 0xBA, 0x00, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_matmul.pc code 113) 6 0xba))
    (fun _ => (jcc_rel32_effect_exact (place_matmul.pc code 113) 6 0xba))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 64) r4 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_matmul.blockAddr code 17) (fall := place_matmul.blockAddr code 14) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b14_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 114) (leaR64Effect (π.pc code 114) 1 (.sib 11 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 11, .gpr 9] []) (.reg (.gpr 1))) #v[11, 9]
    (.letOp (n := 56) (.exec (π.pc code 114) (fun s => s.RIP = (π.pc code 114)) (leaR64Effect (π.pc code 114) 1 (.sib 11 (some 9) 0 .none)) (Reg.operands [.gpr 11, .gpr 9] [])) #v[11, 9]
    (.nil))

theorem instr_b14_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 14)) (place_matmul.pc code 114)
      [0x4B, 0x8D, 0x0C, 0x0B] (o_b14_0 place_matmul)
      rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 115) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 114) (fun s => s.RIP = (place_matmul.pc code 114)) (leaR64Effect (place_matmul.pc code 114) 1 (.sib 11 (some 9) 0 .none))
      [.gpr 11, .gpr 9] [] [.reg 1, .rip] :=
    ((leaR64Effect_footprint (place_matmul.pc code 114) 1 (.sib 11 (some 9) 0 .none)).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4B, 0x8D, 0x0C, 0x0B]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_matmul.pc code 114) 0x4b (by kernel_decide) 1 (.sib 11 (some 9) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_matmul.pc code 114) 0x4b (by kernel_decide) 1 (.sib 11 (some 9) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 115) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b14_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 115) (addR64R64Effect (π.pc code 115) 9 10) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 10] []) (.reg (.gpr 9))) #v[9, 10]
    (.letOp (n := 58) (.exec (π.pc code 115) (fun s => s.RIP = (π.pc code 115)) (addR64R64Effect (π.pc code 115) 9 10) (Reg.operands [.gpr 9, .gpr 10] [])) #v[9, 10]
    (.nil))

theorem instr_b14_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 115)
      [0x4D, 0x01, 0xD1] (o_b14_1 place_matmul)
      rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 116) := by
  have f1 := (spec_4D01D1 (place_matmul.pc code 115)).facts
  have r1 := (spec_4D01D1 (place_matmul.pc code 115)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 116) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b14_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 116) (movdqaXmmXmmEffect (π.pc code 116) 5 6 9) (EffectPart.reads (.reg (.xmm 6)) [.xmm 9] []) (.reg (.xmm 6))) #v[32]
    (.letOp (n := 60) (.exec (π.pc code 116) (fun s => s.RIP = (π.pc code 116)) (movdqaXmmXmmEffect (π.pc code 116) 5 6 9) (Reg.operands [.xmm 9] [])) #v[32]
    (.nil))

theorem instr_b14_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 116)
      [0x66, 0x41, 0x0F, 0x6F, 0xF1] (o_b14_2 place_matmul)
      rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 117) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 116) (fun s => s.RIP = (place_matmul.pc code 116)) (movdqaXmmXmmEffect (place_matmul.pc code 116) 5 6 9)
      [.xmm 9] [] [.xmm 6, .rip] :=
    ((movdqaXmmXmmEffect_footprint (place_matmul.pc code 116) 5 6 9).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x41, 0x0F, 0x6F, 0xF1]) f2
    (fun tsc pf => (StepEffectAt.of_sse2 (movdqa_xmm_xmm_rex_effect_step (place_matmul.pc code 116) 0x41 (by kernel_decide) 0xf1 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movdqa_xmm_xmm_rex_effect_exact (place_matmul.pc code 116) 0x41 (by kernel_decide) 0xf1 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.xmm 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 117) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b14_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 117) (movqXmmM64Effect (π.pc code 117) 5 4 (.sib 1 (some 3) 0 .none)) (EffectPart.reads (.reg (.xmm 4)) [.gpr 1, .gpr 3] []) (.reg (.xmm 4))) #v[55, 3]
    (.letOp (n := 62) (.exec (π.pc code 117) (ForAllInputs (DataLoadPre (π.pc code 117) (fun s => AddrMode.addr (.sib 1 (some 3) 0 .none) s ((π.pc code 117) + BitVec.ofNat 64 5)) 8)) (movqXmmM64Effect (π.pc code 117) 5 4 (.sib 1 (some 3) 0 .none)) (Reg.operands [.gpr 1, .gpr 3] [])) #v[55, 3]
    (.nil))

theorem instr_b14_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 117)
      [0xF3, 0x0F, 0x7E, 0x24, 0x19] (o_b14_3 place_matmul)
      rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (27, 61), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 118) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 117) (ForAllInputs (DataLoadPre (place_matmul.pc code 117) (fun s => AddrMode.addr (.sib 1 (some 3) 0 .none) s ((place_matmul.pc code 117) + BitVec.ofNat 64 5)) 8)) (movqXmmM64Effect (place_matmul.pc code 117) 5 4 (.sib 1 (some 3) 0 .none))
      [.gpr 1, .gpr 3] [] [.xmm 4, .rip] :=
    ((movqXmmM64Effect_footprint (place_matmul.pc code 117) 5 4 (.sib 1 (some 3) 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x7E, 0x24, 0x19]) f3
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movq_xmm_m64_effect_step_data (place_matmul.pc code 117) 4 (.sib 1 (some 3) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movq_xmm_m64_effect_exact_data (place_matmul.pc code 117) 4 (.sib 1 (some 3) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (27, 61), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 118) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b14_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 118) (movqXmmM64Effect (π.pc code 118) 6 0 (.sib 9 (some 5) 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 9, .gpr 5] []) (.reg (.xmm 0))) #v[57, 5]
    (.letOp (n := 64) (.exec (π.pc code 118) (ForAllInputs (DataLoadPre (π.pc code 118) (fun s => AddrMode.addr (.sib 9 (some 5) 0 .none) s ((π.pc code 118) + BitVec.ofNat 64 6)) 8)) (movqXmmM64Effect (π.pc code 118) 6 0 (.sib 9 (some 5) 0 .none)) (Reg.operands [.gpr 9, .gpr 5] [])) #v[57, 5]
    (.nil))

theorem instr_b14_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (27, 61), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 118)
      [0xF3, 0x41, 0x0F, 0x7E, 0x04, 0x29] (o_b14_4 place_matmul)
      rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 119) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 118) (ForAllInputs (DataLoadPre (place_matmul.pc code 118) (fun s => AddrMode.addr (.sib 9 (some 5) 0 .none) s ((place_matmul.pc code 118) + BitVec.ofNat 64 6)) 8)) (movqXmmM64Effect (place_matmul.pc code 118) 6 0 (.sib 9 (some 5) 0 .none))
      [.gpr 9, .gpr 5] [] [.xmm 0, .rip] :=
    ((movqXmmM64Effect_footprint (place_matmul.pc code 118) 6 0 (.sib 9 (some 5) 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x41, 0x0F, 0x7E, 0x04, 0x29]) f4
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movq_xmm_m64_rex_effect_step_data (place_matmul.pc code 118) 0x41 (by kernel_decide) 0 (.sib 9 (some 5) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movq_xmm_m64_rex_effect_exact_data (place_matmul.pc code 118) 0x41 (by kernel_decide) 0 (.sib 9 (some 5) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 119) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b14_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 119) (movdqaXmmXmmEffect (π.pc code 119) 5 5 9) (EffectPart.reads (.reg (.xmm 5)) [.xmm 9] []) (.reg (.xmm 5))) #v[32]
    (.letOp (n := 66) (.exec (π.pc code 119) (fun s => s.RIP = (π.pc code 119)) (movdqaXmmXmmEffect (π.pc code 119) 5 5 9) (Reg.operands [.xmm 9] [])) #v[32]
    (.nil))

theorem instr_b14_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 119)
      [0x66, 0x41, 0x0F, 0x6F, 0xE9] (o_b14_5 place_matmul)
      rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 65), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 120) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 119) (fun s => s.RIP = (place_matmul.pc code 119)) (movdqaXmmXmmEffect (place_matmul.pc code 119) 5 5 9)
      [.xmm 9] [] [.xmm 5, .rip] :=
    ((movdqaXmmXmmEffect_footprint (place_matmul.pc code 119) 5 5 9).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x41, 0x0F, 0x6F, 0xE9]) f5
    (fun tsc pf => (StepEffectAt.of_sse2 (movdqa_xmm_xmm_rex_effect_step (place_matmul.pc code 119) 0x41 (by kernel_decide) 0xe9 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movdqa_xmm_xmm_rex_effect_exact (place_matmul.pc code 119) 0x41 (by kernel_decide) 0xe9 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.xmm 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 65), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 120) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b14_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 120) (movR32R32Effect (π.pc code 120) 3 9 14) (EffectPart.reads (.reg (.gpr 9)) [.gpr 14] []) (.reg (.gpr 9))) #v[14]
    (.letOp (n := 68) (.exec (π.pc code 120) (fun s => s.RIP = (π.pc code 120)) (movR32R32Effect (π.pc code 120) 3 9 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.nil))

theorem instr_b14_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 65), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 120)
      [0x45, 0x89, 0xF1] (o_b14_6 place_matmul)
      rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 65), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 121) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 120) (fun s => s.RIP = (place_matmul.pc code 120)) (movR32R32Effect (place_matmul.pc code 120) 3 9 14)
      [.gpr 14] [] [.reg 9, .rip] :=
    ((movR32R32Effect_footprint (place_matmul.pc code 120) 3 9 14).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x89, 0xF1]) f6
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place_matmul.pc code 120) 0x45 0xf1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place_matmul.pc code 120) 0x45 0xf1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 65), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 121) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b14_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 121) (andR32Imm8Effect (π.pc code 121) 4 9 0xf8) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 121) (fun s => s.RIP = (π.pc code 121)) (andR32Imm8Effect (π.pc code 121) 4 9 0xf8) (Reg.operands [.gpr 9] [])) #v[67]
    (.nil))

theorem instr_b14_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 65), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 121)
      [0x41, 0x83, 0xE1, 0xF8] (o_b14_7 place_matmul)
      rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 65), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 122) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 121) (fun s => s.RIP = (place_matmul.pc code 121)) (andR32Imm8Effect (place_matmul.pc code 121) 4 9 0xf8)
      [.gpr 9] [] [.reg 9, .flags, .rip] :=
    ((andR32Imm8Effect_footprint (place_matmul.pc code 121) 4 9 0xf8).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xE1, 0xF8]) f7
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm8_rex_effect_step (place_matmul.pc code 121) 0x41 0xe1 0xf8 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm8_rex_effect_exact (place_matmul.pc code 121) 0x41 0xe1 0xf8 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 65), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 122) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b14_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 122) (pcmpgtbXmmXmmEffect (π.pc code 122) 4 5 0) (EffectPart.reads (.reg (.xmm 5)) [.xmm 5, .xmm 0] []) (.reg (.xmm 5))) #v[65, 63]
    (.letOp (n := 72) (.exec (π.pc code 122) (fun s => s.RIP = (π.pc code 122)) (pcmpgtbXmmXmmEffect (π.pc code 122) 4 5 0) (Reg.operands [.xmm 5, .xmm 0] [])) #v[65, 63]
    (.nil))

theorem instr_b14_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 65), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 122)
      [0x66, 0x0F, 0x64, 0xE8] (o_b14_8 place_matmul)
      rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 71), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 123) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 122) (fun s => s.RIP = (place_matmul.pc code 122)) (pcmpgtbXmmXmmEffect (place_matmul.pc code 122) 4 5 0)
      [.xmm 5, .xmm 0] [] [.xmm 5, .rip] :=
    ((pcmpgtbXmmXmmEffect_footprint (place_matmul.pc code 122) 4 5 0).facts pre_rip)
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x64, 0xE8]) f8
    (fun tsc pf => (StepEffectAt.of_sse2 (pcmpgtb_xmm_xmm_effect_step (place_matmul.pc code 122) 0xe8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pcmpgtb_xmm_xmm_effect_exact (place_matmul.pc code 122) 0xe8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8 (.reg (.xmm 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 71), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 123) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b14_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 75 :=
  .letOp (n := 73) (.out (π.pc code 123) (pcmpgtbXmmXmmEffect (π.pc code 123) 4 6 4) (EffectPart.reads (.reg (.xmm 6)) [.xmm 6, .xmm 4] []) (.reg (.xmm 6))) #v[59, 61]
    (.letOp (n := 74) (.exec (π.pc code 123) (fun s => s.RIP = (π.pc code 123)) (pcmpgtbXmmXmmEffect (π.pc code 123) 4 6 4) (Reg.operands [.xmm 6, .xmm 4] [])) #v[59, 61]
    (.nil))

theorem instr_b14_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 71), (29, 59), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 123)
      [0x66, 0x0F, 0x64, 0xF4] (o_b14_9 place_matmul)
      rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 71), (29, 73), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 124) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 123) (fun s => s.RIP = (place_matmul.pc code 123)) (pcmpgtbXmmXmmEffect (place_matmul.pc code 123) 4 6 4)
      [.xmm 6, .xmm 4] [] [.xmm 6, .rip] :=
    ((pcmpgtbXmmXmmEffect_footprint (place_matmul.pc code 123) 4 6 4).facts pre_rip)
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x64, 0xF4]) f9
    (fun tsc pf => (StepEffectAt.of_sse2 (pcmpgtb_xmm_xmm_effect_step (place_matmul.pc code 123) 0xf4 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pcmpgtb_xmm_xmm_effect_exact (place_matmul.pc code 123) 0xf4 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f9 (.reg (.xmm 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 71), (29, 73), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 124) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b14_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 75 77 :=
  .letOp (n := 75) (.out (π.pc code 124) (movdqaXmmXmmEffect (π.pc code 124) 5 10 4) (EffectPart.reads (.reg (.xmm 10)) [.xmm 4] []) (.reg (.xmm 10))) #v[61]
    (.letOp (n := 76) (.exec (π.pc code 124) (fun s => s.RIP = (π.pc code 124)) (movdqaXmmXmmEffect (π.pc code 124) 5 10 4) (Reg.operands [.xmm 4] [])) #v[61]
    (.nil))

theorem instr_b14_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 75) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 71), (29, 73), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 124)
      [0x66, 0x44, 0x0F, 0x6F, 0xD4] (o_b14_10 place_matmul)
      rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 71), (29, 73), (30, 30), (31, 31), (32, 32), (33, 75), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 125) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 124) (fun s => s.RIP = (place_matmul.pc code 124)) (movdqaXmmXmmEffect (place_matmul.pc code 124) 5 10 4)
      [.xmm 4] [] [.xmm 10, .rip] :=
    ((movdqaXmmXmmEffect_footprint (place_matmul.pc code 124) 5 10 4).facts pre_rip)
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x44, 0x0F, 0x6F, 0xD4]) f10
    (fun tsc pf => (StepEffectAt.of_sse2 (movdqa_xmm_xmm_rex_effect_step (place_matmul.pc code 124) 0x44 (by kernel_decide) 0xd4 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movdqa_xmm_xmm_rex_effect_exact (place_matmul.pc code 124) 0x44 (by kernel_decide) 0xd4 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 75) (InstrInsideOn.out (n := 75) f10 (.reg (.xmm 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 76) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 71), (29, 73), (30, 30), (31, 31), (32, 32), (33, 75), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 125) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b14_11 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 77 79 :=
  .letOp (n := 77) (.out (π.pc code 125) (addR32R32Effect (π.pc code 125) 3 2 9) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 9] []) (.reg (.gpr 2))) #v[2, 69]
    (.letOp (n := 78) (.exec (π.pc code 125) (fun s => s.RIP = (π.pc code 125)) (addR32R32Effect (π.pc code 125) 3 2 9) (Reg.operands [.gpr 2, .gpr 9] [])) #v[2, 69]
    (.nil))

theorem instr_b14_11 (cm blockCode : CodeMap) :
    InstrStepOn (n := 77) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 71), (29, 73), (30, 30), (31, 31), (32, 32), (33, 75), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 125)
      [0x44, 0x01, 0xCA] (o_b14_11 place_matmul)
      rmap%[(0, 0), (1, 55), (2, 77), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 71), (29, 73), (30, 30), (31, 31), (32, 32), (33, 75), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 126) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 125) (fun s => s.RIP = (place_matmul.pc code 125)) (addR32R32Effect (place_matmul.pc code 125) 3 2 9)
      [.gpr 2, .gpr 9] [] [.reg 2, .flags, .rip] :=
    ((addR32R32Effect_footprint (place_matmul.pc code 125) 3 2 9).facts pre_rip)
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x01, 0xCA]) f11
    (fun tsc pf => (StepEffectAt.of_model (add_r32_r32_rex_effect_step (place_matmul.pc code 125) 0x44 0xca (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_r32_rex_effect_exact (place_matmul.pc code 125) 0x44 0xca (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 77) (InstrInsideOn.out (n := 77) f11 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 78) (ρ' := rmap%[(0, 0), (1, 55), (2, 77), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 71), (29, 73), (30, 30), (31, 31), (32, 32), (33, 75), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 126) f11 r11 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b14_12 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 79 81 :=
  .letOp (n := 79) (.out (π.pc code 126) (movdqaXmmXmmEffect (π.pc code 126) 4 3 0) (EffectPart.reads (.reg (.xmm 3)) [.xmm 0] []) (.reg (.xmm 3))) #v[63]
    (.letOp (n := 80) (.exec (π.pc code 126) (fun s => s.RIP = (π.pc code 126)) (movdqaXmmXmmEffect (π.pc code 126) 4 3 0) (Reg.operands [.xmm 0] [])) #v[63]
    (.nil))

theorem instr_b14_12 (cm blockCode : CodeMap) :
    InstrStepOn (n := 79) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 77), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (27, 61), (28, 71), (29, 73), (30, 30), (31, 31), (32, 32), (33, 75), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 126)
      [0x66, 0x0F, 0x6F, 0xD8] (o_b14_12 place_matmul)
      rmap%[(0, 0), (1, 55), (2, 77), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (26, 79), (27, 61), (28, 71), (29, 73), (30, 30), (31, 31), (32, 32), (33, 75), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 127) := by
  have f12 := (spec_660F6FD8 (place_matmul.pc code 126)).facts
  have r12 := (spec_660F6FD8 (place_matmul.pc code 126)).run cm blockCode
  refine InstrStepOn.ofInside (n := 79) (InstrInsideOn.out (n := 79) f12 (.reg (.xmm 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 80) (ρ' := rmap%[(0, 0), (1, 55), (2, 77), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (26, 79), (27, 61), (28, 71), (29, 73), (30, 30), (31, 31), (32, 32), (33, 75), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 127) f12 r12 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b14_13 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 81 83 :=
  .letOp (n := 81) (.out (π.pc code 127) (andR32Imm8Effect (π.pc code 127) 4 14 0x7) (EffectPart.reads (.flag .ZF) [.gpr 14] []) (.flag .ZF)) #v[14]
    (.letOp (n := 82) (.exec (π.pc code 127) (fun s => s.RIP = (π.pc code 127)) (andR32Imm8Effect (π.pc code 127) 4 14 0x7) (Reg.operands [.gpr 14] [])) #v[14]
    (.nil))

theorem instr_b14_13 (cm blockCode : CodeMap) :
    InstrStepOn (n := 81) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 77), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 63), (24, 24), (25, 25), (26, 79), (27, 61), (28, 71), (29, 73), (30, 30), (31, 31), (32, 32), (33, 75), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 127)
      [0x41, 0x83, 0xE6, 0x07] (o_b14_13 place_matmul)
      rmap%[(0, 0), (1, 55), (2, 77), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (19, 81), (22, 22), (23, 63), (24, 24), (25, 25), (26, 79), (27, 61), (28, 71), (29, 73), (30, 30), (31, 31), (32, 32), (33, 75), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 128) := by
  have f13 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 127) (fun s => s.RIP = (place_matmul.pc code 127)) (andR32Imm8Effect (place_matmul.pc code 127) 4 14 0x7)
      [.gpr 14] [] [.reg 14, .flags, .rip] :=
    ((andR32Imm8Effect_footprint (place_matmul.pc code 127) 4 14 0x7).facts pre_rip)
  have r13 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xE6, 0x07]) f13
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm8_rex_effect_step (place_matmul.pc code 127) 0x41 0xe6 0x7 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm8_rex_effect_exact (place_matmul.pc code 127) 0x41 0xe6 0x7 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 81) (InstrInsideOn.out (n := 81) f13 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 82) (ρ' := rmap%[(0, 0), (1, 55), (2, 77), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (19, 81), (22, 22), (23, 63), (24, 24), (25, 25), (26, 79), (27, 61), (28, 71), (29, 73), (30, 30), (31, 31), (32, 32), (33, 75), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 128) f13 r13 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b14 (π : Placement) : Body LinuxUser.KernelData 83 :=
  .letOp (n := 83) (.out (π.pc code 128) (punpcklbwXmmXmmEffect (π.pc code 128) 4 3 5) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .xmm 5] []) (.reg (.xmm 3))) #v[79, 71]
    (.letOp (n := 84) (.exec (π.pc code 128) (fun s => s.RIP = (π.pc code 128)) (punpcklbwXmmXmmEffect (π.pc code 128) 4 3 5) (Reg.operands [.xmm 3, .xmm 5] [])) #v[79, 71]
    (.terminate (.br ⟨.local 15, RegMap.args [(0, 0), (1, 55), (2, 77), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (19, 81), (22, 22), (23, 63), (24, 24), (25, 25), (26, 83), (27, 61), (28, 71), (29, 73), (30, 30), (31, 31), (32, 32), (33, 75), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 85⟩)))

theorem last_b14 (cm blockCode : CodeMap) :
    InstrLast (n := 83) engineMachine cm blockCode (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) rmap%[(0, 0), (1, 55), (2, 77), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (19, 81), (22, 22), (23, 63), (24, 24), (25, 25), (26, 79), (27, 61), (28, 71), (29, 73), (30, 30), (31, 31), (32, 32), (33, 75), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 128)
      [0x66, 0x0F, 0x60, 0xDD] (t_b14 place_matmul) := by
  have f14 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 128) (fun s => s.RIP = (place_matmul.pc code 128)) (punpcklbwXmmXmmEffect (place_matmul.pc code 128) 4 3 5)
      [.xmm 3, .xmm 5] [] [.xmm 3, .rip] :=
    ((punpcklbwXmmXmmEffect_footprint (place_matmul.pc code 128) 4 3 5).facts pre_rip)
  have r14 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x60, 0xDD]) f14
    (fun tsc pf => (StepEffectAt.of_sse2 (punpcklbw_xmm_xmm_effect_step (place_matmul.pc code 128) 0xdd (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (punpcklbw_xmm_xmm_effect_exact (place_matmul.pc code 128) 0xdd (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 83) (InstrLastInside.out (n := 83) f14 (.reg (.xmm 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 84) (ρ' := rmap%[(0, 0), (1, 55), (2, 77), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (19, 81), (22, 22), (23, 63), (24, 24), (25, 25), (26, 83), (27, 61), (28, 71), (29, 73), (30, 30), (31, 31), (32, 32), (33, 75), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_matmul.pc code 129)) f14 r14 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 85) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b15_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 129) (punpcklbwXmmXmmEffect (π.pc code 129) 5 10 6) (EffectPart.reads (.reg (.xmm 10)) [.xmm 10, .xmm 6] []) (.reg (.xmm 10))) #v[33, 29]
    (.letOp (n := 56) (.exec (π.pc code 129) (fun s => s.RIP = (π.pc code 129)) (punpcklbwXmmXmmEffect (π.pc code 129) 5 10 6) (Reg.operands [.xmm 10, .xmm 6] [])) #v[33, 29]
    (.nil))

theorem instr_b15_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 15)) (place_matmul.pc code 129)
      [0x66, 0x44, 0x0F, 0x60, 0xD6] (o_b15_0 place_matmul)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 130) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 129) (fun s => s.RIP = (place_matmul.pc code 129)) (punpcklbwXmmXmmEffect (place_matmul.pc code 129) 5 10 6)
      [.xmm 10, .xmm 6] [] [.xmm 10, .rip] :=
    ((punpcklbwXmmXmmEffect_footprint (place_matmul.pc code 129) 5 10 6).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x44, 0x0F, 0x60, 0xD6]) f0
    (fun tsc pf => (StepEffectAt.of_sse2 (punpcklbw_xmm_xmm_rex_effect_step (place_matmul.pc code 129) 0x44 (by kernel_decide) 0xd6 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (punpcklbw_xmm_xmm_rex_effect_exact (place_matmul.pc code 129) 0x44 (by kernel_decide) 0xd6 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 130) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b15_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 130) (punpcklbwXmmXmmEffect (π.pc code 130) 4 0 5) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 5] []) (.reg (.xmm 0))) #v[23, 28]
    (.letOp (n := 58) (.exec (π.pc code 130) (fun s => s.RIP = (π.pc code 130)) (punpcklbwXmmXmmEffect (π.pc code 130) 4 0 5) (Reg.operands [.xmm 0, .xmm 5] [])) #v[23, 28]
    (.nil))

theorem instr_b15_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 130)
      [0x66, 0x0F, 0x60, 0xC5] (o_b15_1 place_matmul)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 131) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 130) (fun s => s.RIP = (place_matmul.pc code 130)) (punpcklbwXmmXmmEffect (place_matmul.pc code 130) 4 0 5)
      [.xmm 0, .xmm 5] [] [.xmm 0, .rip] :=
    ((punpcklbwXmmXmmEffect_footprint (place_matmul.pc code 130) 4 0 5).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x60, 0xC5]) f1
    (fun tsc pf => (StepEffectAt.of_sse2 (punpcklbw_xmm_xmm_effect_step (place_matmul.pc code 130) 0xc5 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (punpcklbw_xmm_xmm_effect_exact (place_matmul.pc code 130) 0xc5 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 131) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b15_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 131) (pmullwXmmXmmEffect (π.pc code 131) 5 3 10) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .xmm 10] []) (.reg (.xmm 3))) #v[26, 55]
    (.letOp (n := 60) (.exec (π.pc code 131) (fun s => s.RIP = (π.pc code 131)) (pmullwXmmXmmEffect (π.pc code 131) 5 3 10) (Reg.operands [.xmm 3, .xmm 10] [])) #v[26, 55]
    (.nil))

theorem instr_b15_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 131)
      [0x66, 0x41, 0x0F, 0xD5, 0xDA] (o_b15_2 place_matmul)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 57), (24, 24), (25, 25), (26, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 132) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 131) (fun s => s.RIP = (place_matmul.pc code 131)) (pmullwXmmXmmEffect (place_matmul.pc code 131) 5 3 10)
      [.xmm 3, .xmm 10] [] [.xmm 3, .rip] :=
    ((pmullwXmmXmmEffect_footprint (place_matmul.pc code 131) 5 3 10).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x41, 0x0F, 0xD5, 0xDA]) f2
    (fun tsc pf => (StepEffectAt.of_sse2 (pmullw_xmm_xmm_rex_effect_step (place_matmul.pc code 131) 0x41 (by kernel_decide) 0xda (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pmullw_xmm_xmm_rex_effect_exact (place_matmul.pc code 131) 0x41 (by kernel_decide) 0xda (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.xmm 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 57), (24, 24), (25, 25), (26, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 132) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b15_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 132) (punpcklbwXmmXmmEffect (π.pc code 132) 4 4 6) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 6] []) (.reg (.xmm 4))) #v[27, 29]
    (.letOp (n := 62) (.exec (π.pc code 132) (fun s => s.RIP = (π.pc code 132)) (punpcklbwXmmXmmEffect (π.pc code 132) 4 4 6) (Reg.operands [.xmm 4, .xmm 6] [])) #v[27, 29]
    (.nil))

theorem instr_b15_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 57), (24, 24), (25, 25), (26, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 132)
      [0x66, 0x0F, 0x60, 0xE6] (o_b15_3 place_matmul)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 57), (24, 24), (25, 25), (26, 59), (27, 61), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 133) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 132) (fun s => s.RIP = (place_matmul.pc code 132)) (punpcklbwXmmXmmEffect (place_matmul.pc code 132) 4 4 6)
      [.xmm 4, .xmm 6] [] [.xmm 4, .rip] :=
    ((punpcklbwXmmXmmEffect_footprint (place_matmul.pc code 132) 4 4 6).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x60, 0xE6]) f3
    (fun tsc pf => (StepEffectAt.of_sse2 (punpcklbw_xmm_xmm_effect_step (place_matmul.pc code 132) 0xe6 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (punpcklbw_xmm_xmm_effect_exact (place_matmul.pc code 132) 0xe6 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 57), (24, 24), (25, 25), (26, 59), (27, 61), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 133) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b15_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 133) (pshufdXmmXmmImm8Effect (π.pc code 133) 5 0 0 0x4e) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[57]
    (.letOp (n := 64) (.exec (π.pc code 133) (fun s => s.RIP = (π.pc code 133)) (pshufdXmmXmmImm8Effect (π.pc code 133) 5 0 0 0x4e) (Reg.operands [.xmm 0] [])) #v[57]
    (.nil))

theorem instr_b15_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 57), (24, 24), (25, 25), (26, 59), (27, 61), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 133)
      [0x66, 0x0F, 0x70, 0xC0, 0x4E] (o_b15_4 place_matmul)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 63), (24, 24), (25, 25), (26, 59), (27, 61), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 134) := by
  have f4 := (spec_660F70C04E (place_matmul.pc code 133)).facts
  have r4 := (spec_660F70C04E (place_matmul.pc code 133)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 63), (24, 24), (25, 25), (26, 59), (27, 61), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 134) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b15_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 134) (pshufdXmmXmmImm8Effect (π.pc code 134) 5 4 4 0x4e) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4] []) (.reg (.xmm 4))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 134) (fun s => s.RIP = (π.pc code 134)) (pshufdXmmXmmImm8Effect (π.pc code 134) 5 4 4 0x4e) (Reg.operands [.xmm 4] [])) #v[61]
    (.nil))

theorem instr_b15_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 63), (24, 24), (25, 25), (26, 59), (27, 61), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 134)
      [0x66, 0x0F, 0x70, 0xE4, 0x4E] (o_b15_5 place_matmul)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 63), (24, 24), (25, 25), (26, 59), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 135) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 134) (fun s => s.RIP = (place_matmul.pc code 134)) (pshufdXmmXmmImm8Effect (place_matmul.pc code 134) 5 4 4 0x4e)
      [.xmm 4] [] [.xmm 4, .rip] :=
    ((pshufdXmmXmmImm8Effect_footprint (place_matmul.pc code 134) 5 4 4 0x4e).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x70, 0xE4, 0x4E]) f5
    (fun tsc pf => (StepEffectAt.of_sse2 (pshufd_xmm_xmm_imm8_effect_step (place_matmul.pc code 134) 0xe4 (by kernel_decide) 0x4e) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pshufd_xmm_xmm_imm8_effect_exact (place_matmul.pc code 134) 0xe4 (by kernel_decide) 0x4e) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 63), (24, 24), (25, 25), (26, 59), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 135) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b15_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 135) (pmullwXmmXmmEffect (π.pc code 135) 4 0 4) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 4] []) (.reg (.xmm 0))) #v[63, 65]
    (.letOp (n := 68) (.exec (π.pc code 135) (fun s => s.RIP = (π.pc code 135)) (pmullwXmmXmmEffect (π.pc code 135) 4 0 4) (Reg.operands [.xmm 0, .xmm 4] [])) #v[63, 65]
    (.nil))

theorem instr_b15_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 63), (24, 24), (25, 25), (26, 59), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 135)
      [0x66, 0x0F, 0xD5, 0xC4] (o_b15_6 place_matmul)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 59), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 136) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 135) (fun s => s.RIP = (place_matmul.pc code 135)) (pmullwXmmXmmEffect (place_matmul.pc code 135) 4 0 4)
      [.xmm 0, .xmm 4] [] [.xmm 0, .rip] :=
    ((pmullwXmmXmmEffect_footprint (place_matmul.pc code 135) 4 0 4).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xD5, 0xC4]) f6
    (fun tsc pf => (StepEffectAt.of_sse2 (pmullw_xmm_xmm_effect_step (place_matmul.pc code 135) 0xc4 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pmullw_xmm_xmm_effect_exact (place_matmul.pc code 135) 0xc4 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 59), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 136) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b15_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 136) (movdqaXmmXmmEffect (π.pc code 136) 5 4 8) (EffectPart.reads (.reg (.xmm 4)) [.xmm 8] []) (.reg (.xmm 4))) #v[31]
    (.letOp (n := 70) (.exec (π.pc code 136) (fun s => s.RIP = (π.pc code 136)) (movdqaXmmXmmEffect (π.pc code 136) 5 4 8) (Reg.operands [.xmm 8] [])) #v[31]
    (.nil))

theorem instr_b15_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 59), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 136)
      [0x66, 0x41, 0x0F, 0x6F, 0xE0] (o_b15_7 place_matmul)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 59), (27, 69), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 137) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 136) (fun s => s.RIP = (place_matmul.pc code 136)) (movdqaXmmXmmEffect (place_matmul.pc code 136) 5 4 8)
      [.xmm 8] [] [.xmm 4, .rip] :=
    ((movdqaXmmXmmEffect_footprint (place_matmul.pc code 136) 5 4 8).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x41, 0x0F, 0x6F, 0xE0]) f7
    (fun tsc pf => (StepEffectAt.of_sse2 (movdqa_xmm_xmm_rex_effect_step (place_matmul.pc code 136) 0x41 (by kernel_decide) 0xe0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movdqa_xmm_xmm_rex_effect_exact (place_matmul.pc code 136) 0x41 (by kernel_decide) 0xe0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 59), (27, 69), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 137) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b15_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 137) (pcmpgtwXmmXmmEffect (π.pc code 137) 4 4 3) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 3] []) (.reg (.xmm 4))) #v[69, 59]
    (.letOp (n := 72) (.exec (π.pc code 137) (fun s => s.RIP = (π.pc code 137)) (pcmpgtwXmmXmmEffect (π.pc code 137) 4 4 3) (Reg.operands [.xmm 4, .xmm 3] [])) #v[69, 59]
    (.nil))

theorem instr_b15_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 59), (27, 69), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 137)
      [0x66, 0x0F, 0x65, 0xE3] (o_b15_8 place_matmul)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 59), (27, 71), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 138) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 137) (fun s => s.RIP = (place_matmul.pc code 137)) (pcmpgtwXmmXmmEffect (place_matmul.pc code 137) 4 4 3)
      [.xmm 4, .xmm 3] [] [.xmm 4, .rip] :=
    ((pcmpgtwXmmXmmEffect_footprint (place_matmul.pc code 137) 4 4 3).facts pre_rip)
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x65, 0xE3]) f8
    (fun tsc pf => (StepEffectAt.of_sse2 (pcmpgtw_xmm_xmm_effect_step (place_matmul.pc code 137) 0xe3 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pcmpgtw_xmm_xmm_effect_exact (place_matmul.pc code 137) 0xe3 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 59), (27, 71), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 138) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b15_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 75 :=
  .letOp (n := 73) (.out (π.pc code 138) (movdqaXmmXmmEffect (π.pc code 138) 4 5 3) (EffectPart.reads (.reg (.xmm 5)) [.xmm 3] []) (.reg (.xmm 5))) #v[59]
    (.letOp (n := 74) (.exec (π.pc code 138) (fun s => s.RIP = (π.pc code 138)) (movdqaXmmXmmEffect (π.pc code 138) 4 5 3) (Reg.operands [.xmm 3] [])) #v[59]
    (.nil))

theorem instr_b15_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 59), (27, 71), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 138)
      [0x66, 0x0F, 0x6F, 0xEB] (o_b15_9 place_matmul)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 59), (27, 71), (28, 73), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 139) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 138) (fun s => s.RIP = (place_matmul.pc code 138)) (movdqaXmmXmmEffect (place_matmul.pc code 138) 4 5 3)
      [.xmm 3] [] [.xmm 5, .rip] :=
    ((movdqaXmmXmmEffect_footprint (place_matmul.pc code 138) 4 5 3).facts pre_rip)
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0xEB]) f9
    (fun tsc pf => (StepEffectAt.of_sse2 (movdqa_xmm_xmm_effect_step (place_matmul.pc code 138) 0xeb (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movdqa_xmm_xmm_effect_exact (place_matmul.pc code 138) 0xeb (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f9 (.reg (.xmm 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 59), (27, 71), (28, 73), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 139) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b15_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 75 77 :=
  .letOp (n := 75) (.out (π.pc code 139) (punpcklwdXmmXmmEffect (π.pc code 139) 4 5 4) (EffectPart.reads (.reg (.xmm 5)) [.xmm 5, .xmm 4] []) (.reg (.xmm 5))) #v[73, 71]
    (.letOp (n := 76) (.exec (π.pc code 139) (fun s => s.RIP = (π.pc code 139)) (punpcklwdXmmXmmEffect (π.pc code 139) 4 5 4) (Reg.operands [.xmm 5, .xmm 4] [])) #v[73, 71]
    (.nil))

theorem instr_b15_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 75) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 59), (27, 71), (28, 73), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 139)
      [0x66, 0x0F, 0x61, 0xEC] (o_b15_10 place_matmul)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 59), (27, 71), (28, 75), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 140) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 139) (fun s => s.RIP = (place_matmul.pc code 139)) (punpcklwdXmmXmmEffect (place_matmul.pc code 139) 4 5 4)
      [.xmm 5, .xmm 4] [] [.xmm 5, .rip] :=
    ((punpcklwdXmmXmmEffect_footprint (place_matmul.pc code 139) 4 5 4).facts pre_rip)
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x61, 0xEC]) f10
    (fun tsc pf => (StepEffectAt.of_sse2 (punpcklwd_xmm_xmm_effect_step (place_matmul.pc code 139) 0xec (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (punpcklwd_xmm_xmm_effect_exact (place_matmul.pc code 139) 0xec (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 75) (InstrInsideOn.out (n := 75) f10 (.reg (.xmm 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 76) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 59), (27, 71), (28, 75), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 140) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b15_11 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 77 79 :=
  .letOp (n := 77) (.out (π.pc code 140) (punpcklwdXmmXmmEffect (π.pc code 140) 4 3 4) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .xmm 4] []) (.reg (.xmm 3))) #v[59, 71]
    (.letOp (n := 78) (.exec (π.pc code 140) (fun s => s.RIP = (π.pc code 140)) (punpcklwdXmmXmmEffect (π.pc code 140) 4 3 4) (Reg.operands [.xmm 3, .xmm 4] [])) #v[59, 71]
    (.nil))

theorem instr_b15_11 (cm blockCode : CodeMap) :
    InstrStepOn (n := 77) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 59), (27, 71), (28, 75), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 140)
      [0x66, 0x0F, 0x61, 0xDC] (o_b15_11 place_matmul)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 77), (27, 71), (28, 75), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 141) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 140) (fun s => s.RIP = (place_matmul.pc code 140)) (punpcklwdXmmXmmEffect (place_matmul.pc code 140) 4 3 4)
      [.xmm 3, .xmm 4] [] [.xmm 3, .rip] :=
    ((punpcklwdXmmXmmEffect_footprint (place_matmul.pc code 140) 4 3 4).facts pre_rip)
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x61, 0xDC]) f11
    (fun tsc pf => (StepEffectAt.of_sse2 (punpcklwd_xmm_xmm_effect_step (place_matmul.pc code 140) 0xdc (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (punpcklwd_xmm_xmm_effect_exact (place_matmul.pc code 140) 0xdc (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 77) (InstrInsideOn.out (n := 77) f11 (.reg (.xmm 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 78) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 77), (27, 71), (28, 75), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 141) f11 r11 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b15_12 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 79 81 :=
  .letOp (n := 79) (.out (π.pc code 141) (movdqaXmmXmmEffect (π.pc code 141) 4 4 0) (EffectPart.reads (.reg (.xmm 4)) [.xmm 0] []) (.reg (.xmm 4))) #v[67]
    (.letOp (n := 80) (.exec (π.pc code 141) (fun s => s.RIP = (π.pc code 141)) (movdqaXmmXmmEffect (π.pc code 141) 4 4 0) (Reg.operands [.xmm 0] [])) #v[67]
    (.nil))

theorem instr_b15_12 (cm blockCode : CodeMap) :
    InstrStepOn (n := 79) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 77), (27, 71), (28, 75), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 141)
      [0x66, 0x0F, 0x6F, 0xE0] (o_b15_12 place_matmul)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 77), (27, 79), (28, 75), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 142) := by
  have f12 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 141) (fun s => s.RIP = (place_matmul.pc code 141)) (movdqaXmmXmmEffect (place_matmul.pc code 141) 4 4 0)
      [.xmm 0] [] [.xmm 4, .rip] :=
    ((movdqaXmmXmmEffect_footprint (place_matmul.pc code 141) 4 4 0).facts pre_rip)
  have r12 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0xE0]) f12
    (fun tsc pf => (StepEffectAt.of_sse2 (movdqa_xmm_xmm_effect_step (place_matmul.pc code 141) 0xe0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movdqa_xmm_xmm_effect_exact (place_matmul.pc code 141) 0xe0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 79) (InstrInsideOn.out (n := 79) f12 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 80) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 77), (27, 79), (28, 75), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 142) f12 r12 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b15 (π : Placement) : Body LinuxUser.KernelData 81 :=
  .letOp (n := 81) (.out (π.pc code 142) (padddXmmXmmEffect (π.pc code 142) 4 1 5) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 5] []) (.reg (.xmm 1))) #v[24, 75]
    (.letOp (n := 82) (.exec (π.pc code 142) (fun s => s.RIP = (π.pc code 142)) (padddXmmXmmEffect (π.pc code 142) 4 1 5) (Reg.operands [.xmm 1, .xmm 5] [])) #v[24, 75]
    (.terminate (.br ⟨.local 16, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 81), (25, 25), (26, 77), (27, 79), (28, 75), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 83⟩)))

theorem last_b15 (cm blockCode : CodeMap) :
    InstrLast (n := 81) engineMachine cm blockCode (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 24), (25, 25), (26, 77), (27, 79), (28, 75), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 142)
      [0x66, 0x0F, 0xFE, 0xCD] (t_b15 place_matmul) := by
  have f13 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 142) (fun s => s.RIP = (place_matmul.pc code 142)) (padddXmmXmmEffect (place_matmul.pc code 142) 4 1 5)
      [.xmm 1, .xmm 5] [] [.xmm 1, .rip] :=
    ((padddXmmXmmEffect_footprint (place_matmul.pc code 142) 4 1 5).facts pre_rip)
  have r13 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xFE, 0xCD]) f13
    (fun tsc pf => (StepEffectAt.of_sse2 (paddd_xmm_xmm_effect_step (place_matmul.pc code 142) 0xcd (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (paddd_xmm_xmm_effect_exact (place_matmul.pc code 142) 0xcd (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 81) (InstrLastInside.out (n := 81) f13 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 82) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 67), (24, 81), (25, 25), (26, 77), (27, 79), (28, 75), (29, 29), (30, 30), (31, 31), (32, 32), (33, 55), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_matmul.pc code 143)) f13 r13 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 83) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b16_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 143) (pshufdXmmXmmImm8Effect (π.pc code 143) 5 3 3 0x4e) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3] []) (.reg (.xmm 3))) #v[26]
    (.letOp (n := 56) (.exec (π.pc code 143) (fun s => s.RIP = (π.pc code 143)) (pshufdXmmXmmImm8Effect (π.pc code 143) 5 3 3 0x4e) (Reg.operands [.xmm 3] [])) #v[26]
    (.nil))

theorem instr_b16_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 16)) (place_matmul.pc code 143)
      [0x66, 0x0F, 0x70, 0xDB, 0x4E] (o_b16_0 place_matmul)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 144) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 143) (fun s => s.RIP = (place_matmul.pc code 143)) (pshufdXmmXmmImm8Effect (place_matmul.pc code 143) 5 3 3 0x4e)
      [.xmm 3] [] [.xmm 3, .rip] :=
    ((pshufdXmmXmmImm8Effect_footprint (place_matmul.pc code 143) 5 3 3 0x4e).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x70, 0xDB, 0x4E]) f0
    (fun tsc pf => (StepEffectAt.of_sse2 (pshufd_xmm_xmm_imm8_effect_step (place_matmul.pc code 143) 0xdb (by kernel_decide) 0x4e) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pshufd_xmm_xmm_imm8_effect_exact (place_matmul.pc code 143) 0xdb (by kernel_decide) 0x4e) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 144) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b16_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 144) (padddXmmXmmEffect (π.pc code 144) 4 1 3) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 3] []) (.reg (.xmm 1))) #v[24, 55]
    (.letOp (n := 58) (.exec (π.pc code 144) (fun s => s.RIP = (π.pc code 144)) (padddXmmXmmEffect (π.pc code 144) 4 1 3) (Reg.operands [.xmm 1, .xmm 3] [])) #v[24, 55]
    (.nil))

theorem instr_b16_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 144)
      [0x66, 0x0F, 0xFE, 0xCB] (o_b16_1 place_matmul)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 23), (24, 57), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 145) := by
  have f1 := (spec_660FFECB (place_matmul.pc code 144)).facts
  have r1 := (spec_660FFECB (place_matmul.pc code 144)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 23), (24, 57), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 145) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b16_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 145) (movdqaXmmXmmEffect (π.pc code 145) 5 3 8) (EffectPart.reads (.reg (.xmm 3)) [.xmm 8] []) (.reg (.xmm 3))) #v[31]
    (.letOp (n := 60) (.exec (π.pc code 145) (fun s => s.RIP = (π.pc code 145)) (movdqaXmmXmmEffect (π.pc code 145) 5 3 8) (Reg.operands [.xmm 8] [])) #v[31]
    (.nil))

theorem instr_b16_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 23), (24, 57), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 145)
      [0x66, 0x41, 0x0F, 0x6F, 0xD8] (o_b16_2 place_matmul)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 23), (24, 57), (25, 25), (26, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 146) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 145) (fun s => s.RIP = (place_matmul.pc code 145)) (movdqaXmmXmmEffect (place_matmul.pc code 145) 5 3 8)
      [.xmm 8] [] [.xmm 3, .rip] :=
    ((movdqaXmmXmmEffect_footprint (place_matmul.pc code 145) 5 3 8).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x41, 0x0F, 0x6F, 0xD8]) f2
    (fun tsc pf => (StepEffectAt.of_sse2 (movdqa_xmm_xmm_rex_effect_step (place_matmul.pc code 145) 0x41 (by kernel_decide) 0xd8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movdqa_xmm_xmm_rex_effect_exact (place_matmul.pc code 145) 0x41 (by kernel_decide) 0xd8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.xmm 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 23), (24, 57), (25, 25), (26, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 146) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b16_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 146) (pcmpgtwXmmXmmEffect (π.pc code 146) 4 3 0) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .xmm 0] []) (.reg (.xmm 3))) #v[59, 23]
    (.letOp (n := 62) (.exec (π.pc code 146) (fun s => s.RIP = (π.pc code 146)) (pcmpgtwXmmXmmEffect (π.pc code 146) 4 3 0) (Reg.operands [.xmm 3, .xmm 0] [])) #v[59, 23]
    (.nil))

theorem instr_b16_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 23), (24, 57), (25, 25), (26, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 146)
      [0x66, 0x0F, 0x65, 0xD8] (o_b16_3 place_matmul)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 23), (24, 57), (25, 25), (26, 61), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 147) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 146) (fun s => s.RIP = (place_matmul.pc code 146)) (pcmpgtwXmmXmmEffect (place_matmul.pc code 146) 4 3 0)
      [.xmm 3, .xmm 0] [] [.xmm 3, .rip] :=
    ((pcmpgtwXmmXmmEffect_footprint (place_matmul.pc code 146) 4 3 0).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x65, 0xD8]) f3
    (fun tsc pf => (StepEffectAt.of_sse2 (pcmpgtw_xmm_xmm_effect_step (place_matmul.pc code 146) 0xd8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pcmpgtw_xmm_xmm_effect_exact (place_matmul.pc code 146) 0xd8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.xmm 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 23), (24, 57), (25, 25), (26, 61), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 147) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b16_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 147) (punpcklwdXmmXmmEffect (π.pc code 147) 4 4 3) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 3] []) (.reg (.xmm 4))) #v[27, 61]
    (.letOp (n := 64) (.exec (π.pc code 147) (fun s => s.RIP = (π.pc code 147)) (punpcklwdXmmXmmEffect (π.pc code 147) 4 4 3) (Reg.operands [.xmm 4, .xmm 3] [])) #v[27, 61]
    (.nil))

theorem instr_b16_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 23), (24, 57), (25, 25), (26, 61), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 147)
      [0x66, 0x0F, 0x61, 0xE3] (o_b16_4 place_matmul)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 23), (24, 57), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 148) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 147) (fun s => s.RIP = (place_matmul.pc code 147)) (punpcklwdXmmXmmEffect (place_matmul.pc code 147) 4 4 3)
      [.xmm 4, .xmm 3] [] [.xmm 4, .rip] :=
    ((punpcklwdXmmXmmEffect_footprint (place_matmul.pc code 147) 4 4 3).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x61, 0xE3]) f4
    (fun tsc pf => (StepEffectAt.of_sse2 (punpcklwd_xmm_xmm_effect_step (place_matmul.pc code 147) 0xe3 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (punpcklwd_xmm_xmm_effect_exact (place_matmul.pc code 147) 0xe3 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.xmm 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 23), (24, 57), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 148) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b16_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 148) (punpcklwdXmmXmmEffect (π.pc code 148) 4 0 3) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 3] []) (.reg (.xmm 0))) #v[23, 61]
    (.letOp (n := 66) (.exec (π.pc code 148) (fun s => s.RIP = (π.pc code 148)) (punpcklwdXmmXmmEffect (π.pc code 148) 4 0 3) (Reg.operands [.xmm 0, .xmm 3] [])) #v[23, 61]
    (.nil))

theorem instr_b16_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 23), (24, 57), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 148)
      [0x66, 0x0F, 0x61, 0xC3] (o_b16_5 place_matmul)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 65), (24, 57), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 149) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 148) (fun s => s.RIP = (place_matmul.pc code 148)) (punpcklwdXmmXmmEffect (place_matmul.pc code 148) 4 0 3)
      [.xmm 0, .xmm 3] [] [.xmm 0, .rip] :=
    ((punpcklwdXmmXmmEffect_footprint (place_matmul.pc code 148) 4 0 3).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x61, 0xC3]) f5
    (fun tsc pf => (StepEffectAt.of_sse2 (punpcklwd_xmm_xmm_effect_step (place_matmul.pc code 148) 0xc3 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (punpcklwd_xmm_xmm_effect_exact (place_matmul.pc code 148) 0xc3 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 65), (24, 57), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 149) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b16_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 149) (padddXmmXmmEffect (π.pc code 149) 4 1 4) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 4] []) (.reg (.xmm 1))) #v[57, 63]
    (.letOp (n := 68) (.exec (π.pc code 149) (fun s => s.RIP = (π.pc code 149)) (padddXmmXmmEffect (π.pc code 149) 4 1 4) (Reg.operands [.xmm 1, .xmm 4] [])) #v[57, 63]
    (.nil))

theorem instr_b16_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 65), (24, 57), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 149)
      [0x66, 0x0F, 0xFE, 0xCC] (o_b16_6 place_matmul)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 65), (24, 67), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 150) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 149) (fun s => s.RIP = (place_matmul.pc code 149)) (padddXmmXmmEffect (place_matmul.pc code 149) 4 1 4)
      [.xmm 1, .xmm 4] [] [.xmm 1, .rip] :=
    ((padddXmmXmmEffect_footprint (place_matmul.pc code 149) 4 1 4).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xFE, 0xCC]) f6
    (fun tsc pf => (StepEffectAt.of_sse2 (paddd_xmm_xmm_effect_step (place_matmul.pc code 149) 0xcc (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (paddd_xmm_xmm_effect_exact (place_matmul.pc code 149) 0xcc (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 65), (24, 67), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 150) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b16_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 150) (pshufdXmmXmmImm8Effect (π.pc code 150) 5 0 0 0x4e) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[65]
    (.letOp (n := 70) (.exec (π.pc code 150) (fun s => s.RIP = (π.pc code 150)) (pshufdXmmXmmImm8Effect (π.pc code 150) 5 0 0 0x4e) (Reg.operands [.xmm 0] [])) #v[65]
    (.nil))

theorem instr_b16_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 65), (24, 67), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 150)
      [0x66, 0x0F, 0x70, 0xC0, 0x4E] (o_b16_7 place_matmul)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 69), (24, 67), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 151) := by
  have f7 := (spec_660F70C04E (place_matmul.pc code 150)).facts
  have r7 := (spec_660F70C04E (place_matmul.pc code 150)).run cm blockCode
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 69), (24, 67), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 151) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b16_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 151) (padddXmmXmmEffect (π.pc code 151) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0] []) (.reg (.xmm 1))) #v[67, 69]
    (.letOp (n := 72) (.exec (π.pc code 151) (fun s => s.RIP = (π.pc code 151)) (padddXmmXmmEffect (π.pc code 151) 4 1 0) (Reg.operands [.xmm 1, .xmm 0] [])) #v[67, 69]
    (.nil))

theorem instr_b16_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 69), (24, 67), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 151)
      [0x66, 0x0F, 0xFE, 0xC8] (o_b16_8 place_matmul)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 69), (24, 71), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 152) := by
  have f8 := (spec_660FFEC8 (place_matmul.pc code 151)).facts
  have r8 := (spec_660FFEC8 (place_matmul.pc code 151)).run cm blockCode
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 69), (24, 71), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 152) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b16_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 75 :=
  .letOp (n := 73) (.out (π.pc code 152) (movdqaXmmXmmEffect (π.pc code 152) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[71]
    (.letOp (n := 74) (.exec (π.pc code 152) (fun s => s.RIP = (π.pc code 152)) (movdqaXmmXmmEffect (π.pc code 152) 4 0 1) (Reg.operands [.xmm 1] [])) #v[71]
    (.nil))

theorem instr_b16_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 69), (24, 71), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 152)
      [0x66, 0x0F, 0x6F, 0xC1] (o_b16_9 place_matmul)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 73), (24, 71), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 153) := by
  have f9 := (spec_660F6FC1 (place_matmul.pc code 152)).facts
  have r9 := (spec_660F6FC1 (place_matmul.pc code 152)).run cm blockCode
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f9 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 73), (24, 71), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 153) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b16_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 75 77 :=
  .letOp (n := 75) (.out (π.pc code 153) (psrlqXmmImm8Effect (π.pc code 153) 5 0 0x20) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[73]
    (.letOp (n := 76) (.exec (π.pc code 153) (fun s => s.RIP = (π.pc code 153)) (psrlqXmmImm8Effect (π.pc code 153) 5 0 0x20) (Reg.operands [.xmm 0] [])) #v[73]
    (.nil))

theorem instr_b16_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 75) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 73), (24, 71), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 153)
      [0x66, 0x0F, 0x73, 0xD0, 0x20] (o_b16_10 place_matmul)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 75), (24, 71), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 154) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 153) (fun s => s.RIP = (place_matmul.pc code 153)) (psrlqXmmImm8Effect (place_matmul.pc code 153) 5 0 0x20)
      [.xmm 0] [] [.xmm 0, .rip] :=
    ((psrlqXmmImm8Effect_footprint (place_matmul.pc code 153) 5 0 0x20).facts pre_rip)
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x73, 0xD0, 0x20]) f10
    (fun tsc pf => (StepEffectAt.of_sse2 (psrlq_xmm_imm8_effect_step (place_matmul.pc code 153) 0xd0 (by kernel_decide) (by kernel_decide) 0x20) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (psrlq_xmm_imm8_effect_exact (place_matmul.pc code 153) 0xd0 (by kernel_decide) (by kernel_decide) 0x20) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 75) (InstrInsideOn.out (n := 75) f10 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 76) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 75), (24, 71), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 154) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b16_11 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 77 79 :=
  .letOp (n := 77) (.out (π.pc code 154) (padddXmmXmmEffect (π.pc code 154) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0] []) (.reg (.xmm 1))) #v[71, 75]
    (.letOp (n := 78) (.exec (π.pc code 154) (fun s => s.RIP = (π.pc code 154)) (padddXmmXmmEffect (π.pc code 154) 4 1 0) (Reg.operands [.xmm 1, .xmm 0] [])) #v[71, 75]
    (.nil))

theorem instr_b16_11 (cm blockCode : CodeMap) :
    InstrStepOn (n := 77) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 75), (24, 71), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 154)
      [0x66, 0x0F, 0xFE, 0xC8] (o_b16_11 place_matmul)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 75), (24, 77), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 155) := by
  have f11 := (spec_660FFEC8 (place_matmul.pc code 154)).facts
  have r11 := (spec_660FFEC8 (place_matmul.pc code 154)).run cm blockCode
  refine InstrStepOn.ofInside (n := 77) (InstrInsideOn.out (n := 77) f11 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 78) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 75), (24, 77), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 155) f11 r11 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b16_12 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 79 81 :=
  .letOp (n := 79) (.out (π.pc code 155) (movdR32XmmEffect (π.pc code 155) 4 1 1) (EffectPart.reads (.reg (.gpr 1)) [.xmm 1] []) (.reg (.gpr 1))) #v[77]
    (.letOp (n := 80) (.exec (π.pc code 155) (fun s => s.RIP = (π.pc code 155)) (movdR32XmmEffect (π.pc code 155) 4 1 1) (Reg.operands [.xmm 1] [])) #v[77]
    (.nil))

theorem instr_b16_12 (cm blockCode : CodeMap) :
    InstrStepOn (n := 79) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 75), (24, 77), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 155)
      [0x66, 0x0F, 0x7E, 0xC9] (o_b16_12 place_matmul)
      rmap%[(0, 0), (1, 79), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 75), (24, 77), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 156) := by
  have f12 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 155) (fun s => s.RIP = (place_matmul.pc code 155)) (movdR32XmmEffect (place_matmul.pc code 155) 4 1 1)
      [.xmm 1] [] [.reg 1, .rip] :=
    ((movdR32XmmEffect_footprint (place_matmul.pc code 155) 4 1 1).facts pre_rip)
  have r12 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x7E, 0xC9]) f12
    (fun tsc pf => (StepEffectAt.of_sse2 (movd_r32_xmm_effect_step (place_matmul.pc code 155) 0xc9 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movd_r32_xmm_effect_exact (place_matmul.pc code 155) 0xc9 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 79) (InstrInsideOn.out (n := 79) f12 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 80) (ρ' := rmap%[(0, 0), (1, 79), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 75), (24, 77), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 156) f12 r12 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b16 (_π : Placement) : Body LinuxUser.KernelData 81 :=
  .letOp (n := 81) (.pure (condOp 4)) #v[19]
    (.terminate (.condBr (Fin.last 81) ⟨.local 24, RegMap.args [(0, 0), (1, 79), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 75), (24, 77), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 82⟩ ⟨.local 17, RegMap.args [(0, 0), (1, 79), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 75), (24, 77), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 82⟩))

theorem last_b16 (cm blockCode : CodeMap) :
    InstrLast (n := 81) engineMachine cm blockCode (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) rmap%[(0, 0), (1, 79), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (19, 19), (22, 22), (23, 75), (24, 77), (25, 25), (26, 61), (27, 63), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 156)
      [0x0F, 0x84, 0x12, 0x01, 0x00, 0x00] (t_b16 place_matmul) := by
  have r13 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x12, 0x01, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_matmul.pc code 156) 4 0x112))
    (fun _ => (jcc_rel32_effect_exact (place_matmul.pc code 156) 4 0x112))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 81) r13 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_matmul.blockAddr code 24) (fall := place_matmul.blockAddr code 17) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b17_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 157) (leaR32Effect (π.pc code 157) 4 9 (.sib 7 (some 2) 0 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 7, .gpr 2] []) (.reg (.gpr 9))) #v[7, 2]
    (.letOp (n := 56) (.exec (π.pc code 157) (fun s => s.RIP = (π.pc code 157)) (leaR32Effect (π.pc code 157) 4 9 (.sib 7 (some 2) 0 .none)) (Reg.operands [.gpr 7, .gpr 2] [])) #v[7, 2]
    (.nil))

theorem instr_b17_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 17)) (place_matmul.pc code 157)
      [0x44, 0x8D, 0x0C, 0x17] (o_b17_0 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 158) := by
  have f0 := (spec_448D0C17 (place_matmul.pc code 157)).facts
  have r0 := (spec_448D0C17 (place_matmul.pc code 157)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 158) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b17_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 158) (leaR32Effect (π.pc code 158) 4 14 (.sib 0 (some 2) 0 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 0, .gpr 2] []) (.reg (.gpr 14))) #v[0, 2]
    (.letOp (n := 58) (.exec (π.pc code 158) (fun s => s.RIP = (π.pc code 158)) (leaR32Effect (π.pc code 158) 4 14 (.sib 0 (some 2) 0 .none)) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 2]
    (.nil))

theorem instr_b17_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 158)
      [0x44, 0x8D, 0x34, 0x10] (o_b17_1 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 159) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 158) (fun s => s.RIP = (place_matmul.pc code 158)) (leaR32Effect (place_matmul.pc code 158) 4 14 (.sib 0 (some 2) 0 .none))
      [.gpr 0, .gpr 2] [] [.reg 14, .rip] :=
    ((leaR32Effect_footprint (place_matmul.pc code 158) 4 14 (.sib 0 (some 2) 0 .none)).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8D, 0x34, 0x10]) f1
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place_matmul.pc code 158) 0x44 (by kernel_decide) 6 (.sib 0 (some 2) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place_matmul.pc code 158) 0x44 (by kernel_decide) 6 (.sib 0 (some 2) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 159) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b17_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 159) (movsxdR64R32Effect (π.pc code 159) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 159) (fun s => s.RIP = (π.pc code 159)) (movsxdR64R32Effect (π.pc code 159) 3 9 9) (Reg.operands [.gpr 9] [])) #v[55]
    (.nil))

theorem instr_b17_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 159)
      [0x4D, 0x63, 0xC9] (o_b17_2 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 160) := by
  have f2 := (spec_4D63C9 (place_matmul.pc code 159)).facts
  have r2 := (spec_4D63C9 (place_matmul.pc code 159)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 160) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

end ProvableZdr.Llama2c.Img.Fn.matmul
