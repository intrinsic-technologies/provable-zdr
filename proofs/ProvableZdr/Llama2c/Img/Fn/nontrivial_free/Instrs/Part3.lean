/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.nontrivial_free
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cmpxchg
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.MovapsStore
import X86Proofs.Lift.Generated.Footprints.Movdqa
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movups
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Punpcklqdq
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Sections
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.nontrivial_free

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_4881E200F0FFFF (p : BitVec 64) :
    EngineSpec p [0x48, 0x81, 0xE2, 0x00, 0xF0, 0xFF, 0xFF] (fun s => s.RIP = p) (andR64Imm32Effect p 2 0xfffff000)
      [.gpr 2] [] [.reg 2, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x81, 0xE2, 0x00, 0xF0, 0xFF, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (and_r64_imm32_effect_step p 0x48 0xe2 0xfffff000 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r64_imm32_effect_exact p 0x48 0xe2 0xfffff000 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((andR64Imm32Effect_footprint p 2 0xfffff000).facts pre_rip)

private theorem spec_660FEFC9 (p : BitVec 64) :
    EngineSpec p [0x66, 0x0F, 0xEF, 0xC9] (fun s => s.RIP = p) (pxorXmmXmmEffect p 4 1 1)
      [.xmm 1, .xmm 1] [] [.xmm 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xEF, 0xC9]) ?f
    (fun tsc pf => (StepEffectAt.of_sse2 (pxor_xmm_xmm_effect_step p 0xc9 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pxor_xmm_xmm_effect_exact p 0xc9 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((pxorXmmXmmEffect_footprint p 4 1 1).facts pre_rip)

private theorem spec_0F110B (p : BitVec 64) :
    EngineSpec p [0x0F, 0x11, 0x0B] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 3 .none) s (p + BitVec.ofNat 64 3)) 16)) (movupsM128XmmEffect p 3 1 (.base 3 .none))
      [.xmm 1, .gpr 3] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x0B]) ?f
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data p 1 (.base 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data p 1 (.base 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movupsM128XmmEffect_footprint p 3 1 (.base 3 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_488B4310 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0x43, 0x10] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s (p + BitVec.ofNat 64 4)) 8)) (movR64M64Effect p 0 (.base 3 (.d8 0x10)))
      [.gpr 3] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x43, 0x10]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 0 (.base 3 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_0F1103 (p : BitVec 64) :
    EngineSpec p [0x0F, 0x11, 0x03] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 3 .none) s (p + BitVec.ofNat 64 3)) 16)) (movupsM128XmmEffect p 3 0 (.base 3 .none))
      [.xmm 0, .gpr 3] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x03]) ?f
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data p 0 (.base 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data p 0 (.base 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movupsM128XmmEffect_footprint p 3 0 (.base 3 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

noncomputable def t_b49 (π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.out (π.pc code 160) (andR64Imm32Effect (π.pc code 160) 2 0xfffff000) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 160) (fun s => s.RIP = (π.pc code 160)) (andR64Imm32Effect (π.pc code 160) 2 0xfffff000) (Reg.operands [.gpr 2] [])) #v[55]
    (.terminate (.br ⟨.local 50, RegMap.args [(0, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))

theorem last_b49 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_nontrivial_free ctx (ir place_nontrivial_free)) rmap%[(0, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 160)
      [0x48, 0x81, 0xE2, 0x00, 0xF0, 0xFF, 0xFF] (t_b49 place_nontrivial_free) := by
  have f2 := (spec_4881E200F0FFFF (place_nontrivial_free.pc code 160)).facts
  have r2 := (spec_4881E200F0FFFF (place_nontrivial_free.pc code 160)).run cm blockCode
  refine InstrLast.ofInside (n := 59) (InstrLastInside.out (n := 59) f2 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 60) (ρ' := rmap%[(0, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_nontrivial_free.pc code 161)) f2 r2 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 61) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b50_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 161) (pxorXmmXmmEffect (π.pc code 161) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 56) (.exec (π.pc code 161) (fun s => s.RIP = (π.pc code 161)) (pxorXmmXmmEffect (π.pc code 161) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.nil))

theorem instr_b50_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 50)) (place_nontrivial_free.pc code 161)
      [0x66, 0x0F, 0xEF, 0xC9] (o_b50_0 place_nontrivial_free)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 162) := by
  have f0 := (spec_660FEFC9 (place_nontrivial_free.pc code 161)).facts
  have r0 := (spec_660FEFC9 (place_nontrivial_free.pc code 161)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 162) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b50_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 162) (ForAllInputs (DataStorePre (π.pc code 162) (fun s => AddrMode.addr (.base 3 (.d8 0x20)) s ((π.pc code 162) + BitVec.ofNat 64 8)) 8)) (movM64Imm32Effect (π.pc code 162) (.base 3 (.d8 0x20)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil)

theorem instr_b50_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 162)
      [0x48, 0xC7, 0x43, 0x20, 0x00, 0x00, 0x00, 0x00] (o_b50_1 place_nontrivial_free)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 163) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 162) (ForAllInputs (DataStorePre (place_nontrivial_free.pc code 162) (fun s => AddrMode.addr (.base 3 (.d8 0x20)) s ((place_nontrivial_free.pc code 162) + BitVec.ofNat 64 8)) 8)) (movM64Imm32Effect (place_nontrivial_free.pc code 162) (.base 3 (.d8 0x20)) 0x0)
      [.gpr 3] [] [.rip] :=
    ((movM64Imm32Effect_footprint (place_nontrivial_free.pc code 162) (.base 3 (.d8 0x20)) 0x0).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC7, 0x43, 0x20, 0x00, 0x00, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data (place_nontrivial_free.pc code 162) 0x48 (by kernel_decide) (.base 3 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data (place_nontrivial_free.pc code 162) 0x48 (by kernel_decide) (.base 3 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 163) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b50_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 59 :=
  .letOp (n := 58) (.exec (π.pc code 163) (ForAllInputs (DataStorePre (π.pc code 163) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 163) + BitVec.ofNat 64 3)) 16)) (movupsM128XmmEffect (π.pc code 163) 3 1 (.base 3 .none)) (Reg.operands [.xmm 1, .gpr 3] [])) #v[55, 3]
    (.nil)

theorem instr_b50_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 163)
      [0x0F, 0x11, 0x0B] (o_b50_2 place_nontrivial_free)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 164) := by
  have f2 := (spec_0F110B (place_nontrivial_free.pc code 163)).facts
  have r2 := (spec_0F110B (place_nontrivial_free.pc code 163)).run cm blockCode
  exact InstrStepOn.ofInside (n := 58) (InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 164) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b50_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 60 :=
  .letOp (n := 59) (.exec (π.pc code 164) (ForAllInputs (DataStorePre (π.pc code 164) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((π.pc code 164) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 164) 4 1 (.base 3 (.d8 0x10))) (Reg.operands [.xmm 1, .gpr 3] [])) #v[55, 3]
    (.nil)

theorem instr_b50_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 164)
      [0x0F, 0x11, 0x4B, 0x10] (o_b50_3 place_nontrivial_free)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 165) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 164) (ForAllInputs (DataStorePre (place_nontrivial_free.pc code 164) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((place_nontrivial_free.pc code 164) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (place_nontrivial_free.pc code 164) 4 1 (.base 3 (.d8 0x10)))
      [.xmm 1, .gpr 3] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place_nontrivial_free.pc code 164) 4 1 (.base 3 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x4B, 0x10]) f3
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place_nontrivial_free.pc code 164) 1 (.base 3 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place_nontrivial_free.pc code 164) 1 (.base 3 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 59) (InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 165) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b50_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 165) (movR64M64Effect (π.pc code 165) 1 (.rip (π.rel32 code 9))) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 61) (.exec (π.pc code 165) (ForAllInputs (DataLoadPre (π.pc code 165) (fun s => AddrMode.addr (.rip (π.rel32 code 9)) s ((π.pc code 165) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 165) 1 (.rip (π.rel32 code 9))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b50_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 165)
      [0x48, 0x8B, 0x0D, 0xE1, 0x0C, 0x01, 0x00] (o_b50_4 place_nontrivial_free)
      rmap%[(0, 0), (1, 60), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 166) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 165) (ForAllInputs (DataLoadPre (place_nontrivial_free.pc code 165) (fun s => AddrMode.addr (.rip (place_nontrivial_free.rel32 code 9)) s ((place_nontrivial_free.pc code 165) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (place_nontrivial_free.pc code 165) 1 (.rip (place_nontrivial_free.rel32 code 9)))
      [] [] [.reg 1, .rip] :=
    ((movR64M64Effect_footprint (place_nontrivial_free.pc code 165) 1 (.rip (place_nontrivial_free.rel32 code 9))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x0D, 0xE1, 0x0C, 0x01, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_nontrivial_free.pc code 165) 0x48 (by kernel_decide) 1 (.rip (place_nontrivial_free.rel32 code 9)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_nontrivial_free.pc code 165) 0x48 (by kernel_decide) 1 (.rip (place_nontrivial_free.rel32 code 9)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f4 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 60), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 166) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b50_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 64 :=
  .letOp (n := 62) (.out (π.pc code 166) (testR64R64Effect (π.pc code 166) 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[60, 60]
    (.letOp (n := 63) (.exec (π.pc code 166) (fun s => s.RIP = (π.pc code 166)) (testR64R64Effect (π.pc code 166) 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[60, 60]
    (.nil))

theorem instr_b50_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 0), (1, 60), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 166)
      [0x48, 0x85, 0xC9] (o_b50_5 place_nontrivial_free)
      rmap%[(0, 0), (1, 60), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 167) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 166) (fun s => s.RIP = (place_nontrivial_free.pc code 166)) (testR64R64Effect (place_nontrivial_free.pc code 166) 1 1)
      [.gpr 1, .gpr 1] [] [.flags, .rip] :=
    ((testR64R64Effect_footprint (place_nontrivial_free.pc code 166) 1 1).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x85, 0xC9]) f5
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step (place_nontrivial_free.pc code 166) 0x48 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact (place_nontrivial_free.pc code 166) 0x48 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 62) (InstrInsideOn.out (n := 62) f5 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 0), (1, 60), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 167) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b50 (_π : Placement) : Body LinuxUser.KernelData 64 :=
  .letOp (n := 64) (.pure (condOp 4)) #v[62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 66, RegMap.args [(0, 0), (1, 60), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 51, RegMap.args [(0, 0), (1, 60), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩))

theorem last_b50 (cm blockCode : CodeMap) :
    InstrLast (n := 64) engineMachine cm blockCode (ReachedV engineMachine cm code place_nontrivial_free ctx (ir place_nontrivial_free)) rmap%[(0, 0), (1, 60), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 167)
      [0x0F, 0x84, 0xD7, 0x00, 0x00, 0x00] (t_b50 place_nontrivial_free) := by
  have r6 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0xD7, 0x00, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_nontrivial_free.pc code 167) 4 0xd7))
    (fun _ => (jcc_rel32_effect_exact (place_nontrivial_free.pc code 167) 4 0xd7))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 64) r6 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_nontrivial_free.blockAddr code 66) (fall := place_nontrivial_free.blockAddr code 51) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b51_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 168) (ForAllInputs (DataStorePre (π.pc code 168) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 168) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 168) 1 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 1, .gpr 3] [])) #v[1, 3]
    (.nil)

theorem instr_b51_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 51)) (place_nontrivial_free.pc code 168)
      [0x48, 0x89, 0x4B, 0x08] (o_b51_0 place_nontrivial_free)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 169) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 168) (ForAllInputs (DataStorePre (place_nontrivial_free.pc code 168) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((place_nontrivial_free.pc code 168) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (place_nontrivial_free.pc code 168) 1 (.base 3 (.d8 0x8)))
      [.gpr 1, .gpr 3] [] [.rip] :=
    ((movM64R64Effect_footprint (place_nontrivial_free.pc code 168) 1 (.base 3 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x4B, 0x08]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_nontrivial_free.pc code 168) 0x48 (by kernel_decide) 1 (.base 3 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_nontrivial_free.pc code 168) 0x48 (by kernel_decide) 1 (.base 3 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 169) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b51_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 169) (movR64M64Effect (π.pc code 169) 1 (.base 1 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 57) (.exec (π.pc code 169) (ForAllInputs (DataLoadPre (π.pc code 169) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 169) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 169) 1 (.base 1 .none)) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil))

theorem instr_b51_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 169)
      [0x48, 0x8B, 0x09] (o_b51_1 place_nontrivial_free)
      rmap%[(0, 0), (1, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 170) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 169) (ForAllInputs (DataLoadPre (place_nontrivial_free.pc code 169) (fun s => AddrMode.addr (.base 1 .none) s ((place_nontrivial_free.pc code 169) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (place_nontrivial_free.pc code 169) 1 (.base 1 .none))
      [.gpr 1] [] [.reg 1, .rip] :=
    ((movR64M64Effect_footprint (place_nontrivial_free.pc code 169) 1 (.base 1 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x09]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_nontrivial_free.pc code 169) 0x48 (by kernel_decide) 1 (.base 1 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_nontrivial_free.pc code 169) 0x48 (by kernel_decide) 1 (.base 1 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 170) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b51_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 59 :=
  .letOp (n := 58) (.exec (π.pc code 170) (ForAllInputs (DataStorePre (π.pc code 170) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 170) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 170) 1 (.base 3 .none)) (Reg.operands [.gpr 1, .gpr 3] [])) #v[56, 3]
    (.nil)

theorem instr_b51_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (1, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 170)
      [0x48, 0x89, 0x0B] (o_b51_2 place_nontrivial_free)
      rmap%[(0, 0), (1, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 171) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 170) (ForAllInputs (DataStorePre (place_nontrivial_free.pc code 170) (fun s => AddrMode.addr (.base 3 .none) s ((place_nontrivial_free.pc code 170) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (place_nontrivial_free.pc code 170) 1 (.base 3 .none))
      [.gpr 1, .gpr 3] [] [.rip] :=
    ((movM64R64Effect_footprint (place_nontrivial_free.pc code 170) 1 (.base 3 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x0B]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_nontrivial_free.pc code 170) 0x48 (by kernel_decide) 1 (.base 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_nontrivial_free.pc code 170) 0x48 (by kernel_decide) 1 (.base 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 58) (InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 171) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b51_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 60 :=
  .letOp (n := 59) (.exec (π.pc code 171) (ForAllInputs (DataStorePre (π.pc code 171) (fun s => AddrMode.addr (.base 1 (.d8 0x8)) s ((π.pc code 171) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 171) 3 (.base 1 (.d8 0x8))) (Reg.operands [.gpr 3, .gpr 1] [])) #v[3, 56]
    (.nil)

theorem instr_b51_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 171)
      [0x48, 0x89, 0x59, 0x08] (o_b51_3 place_nontrivial_free)
      rmap%[(0, 0), (1, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 172) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 171) (ForAllInputs (DataStorePre (place_nontrivial_free.pc code 171) (fun s => AddrMode.addr (.base 1 (.d8 0x8)) s ((place_nontrivial_free.pc code 171) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (place_nontrivial_free.pc code 171) 3 (.base 1 (.d8 0x8)))
      [.gpr 3, .gpr 1] [] [.rip] :=
    ((movM64R64Effect_footprint (place_nontrivial_free.pc code 171) 3 (.base 1 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x59, 0x08]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_nontrivial_free.pc code 171) 0x48 (by kernel_decide) 3 (.base 1 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_nontrivial_free.pc code 171) 0x48 (by kernel_decide) 3 (.base 1 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 59) (InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 172) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b51_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 172) (movR64M64Effect (π.pc code 172) 1 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 61) (.exec (π.pc code 172) (ForAllInputs (DataLoadPre (π.pc code 172) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 172) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 172) 1 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b51_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (1, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 172)
      [0x48, 0x8B, 0x4B, 0x08] (o_b51_4 place_nontrivial_free)
      rmap%[(0, 0), (1, 60), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 173) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 172) (ForAllInputs (DataLoadPre (place_nontrivial_free.pc code 172) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((place_nontrivial_free.pc code 172) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (place_nontrivial_free.pc code 172) 1 (.base 3 (.d8 0x8)))
      [.gpr 3] [] [.reg 1, .rip] :=
    ((movR64M64Effect_footprint (place_nontrivial_free.pc code 172) 1 (.base 3 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x4B, 0x08]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_nontrivial_free.pc code 172) 0x48 (by kernel_decide) 1 (.base 3 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_nontrivial_free.pc code 172) 0x48 (by kernel_decide) 1 (.base 3 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f4 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 60), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 173) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b51_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 63 :=
  .letOp (n := 62) (.exec (π.pc code 173) (ForAllInputs (DataStorePre (π.pc code 173) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 173) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 173) 3 (.base 1 .none)) (Reg.operands [.gpr 3, .gpr 1] [])) #v[3, 60]
    (.nil)

theorem instr_b51_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 0), (1, 60), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 173)
      [0x48, 0x89, 0x19] (o_b51_5 place_nontrivial_free)
      rmap%[(0, 0), (1, 60), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 174) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 173) (ForAllInputs (DataStorePre (place_nontrivial_free.pc code 173) (fun s => AddrMode.addr (.base 1 .none) s ((place_nontrivial_free.pc code 173) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (place_nontrivial_free.pc code 173) 3 (.base 1 .none))
      [.gpr 3, .gpr 1] [] [.rip] :=
    ((movM64R64Effect_footprint (place_nontrivial_free.pc code 173) 3 (.base 1 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x19]) f5
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_nontrivial_free.pc code 173) 0x48 (by kernel_decide) 3 (.base 1 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_nontrivial_free.pc code 173) 0x48 (by kernel_decide) 3 (.base 1 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 62) (InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 60), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 174) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b51 (_π : Placement) : Body LinuxUser.KernelData 63 :=
  .terminate (.br ⟨.local 13, RegMap.args [(0, 0), (1, 60), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)

theorem last_b51 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place_nontrivial_free ctx (ir place_nontrivial_free)) rmap%[(0, 0), (1, 60), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 174)
      [0xE9, 0xF8, 0xFD, 0xFF, 0xFF] (t_b51 place_nontrivial_free) := by
  have r6 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xF8, 0xFD, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_nontrivial_free.pc code 174) 0xfffffdf8 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_nontrivial_free.pc code 174) 0xfffffdf8 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 63) r6 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_nontrivial_free.blockAddr code 13) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b52_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 175) (movR64M64Effect (π.pc code 175) 6 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 3] []) (.reg (.gpr 6))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 175) (ForAllInputs (DataLoadPre (π.pc code 175) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 175) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 175) 6 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b52_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 52)) (place_nontrivial_free.pc code 175)
      [0x48, 0x8B, 0x73, 0x08] (o_b52_0 place_nontrivial_free)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 176) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 175) (ForAllInputs (DataLoadPre (place_nontrivial_free.pc code 175) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((place_nontrivial_free.pc code 175) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (place_nontrivial_free.pc code 175) 6 (.base 3 (.d8 0x8)))
      [.gpr 3] [] [.reg 6, .rip] :=
    ((movR64M64Effect_footprint (place_nontrivial_free.pc code 175) 6 (.base 3 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x73, 0x08]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_nontrivial_free.pc code 175) 0x48 (by kernel_decide) 6 (.base 3 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_nontrivial_free.pc code 175) 0x48 (by kernel_decide) 6 (.base 3 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 176) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b52_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 176) (ForAllInputs (DataStorePre (π.pc code 176) (fun s => AddrMode.addr (.sib 8 (some 1) 3 .none) s ((π.pc code 176) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 176) 6 (.sib 8 (some 1) 3 .none)) (Reg.operands [.gpr 6, .gpr 8, .gpr 1] [])) #v[55, 8, 1]
    (.nil)

theorem instr_b52_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 176)
      [0x49, 0x89, 0x34, 0xC8] (o_b52_1 place_nontrivial_free)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 177) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 176) (ForAllInputs (DataStorePre (place_nontrivial_free.pc code 176) (fun s => AddrMode.addr (.sib 8 (some 1) 3 .none) s ((place_nontrivial_free.pc code 176) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (place_nontrivial_free.pc code 176) 6 (.sib 8 (some 1) 3 .none))
      [.gpr 6, .gpr 8, .gpr 1] [] [.rip] :=
    ((movM64R64Effect_footprint (place_nontrivial_free.pc code 176) 6 (.sib 8 (some 1) 3 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x89, 0x34, 0xC8]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_nontrivial_free.pc code 176) 0x49 (by kernel_decide) 6 (.sib 8 (some 1) 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_nontrivial_free.pc code 176) 0x49 (by kernel_decide) 6 (.sib 8 (some 1) 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 177) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b52 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .terminate (.br ⟨.local 41, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩)

theorem last_b52 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_nontrivial_free ctx (ir place_nontrivial_free)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 177)
      [0xE9, 0x2B, 0xFF, 0xFF, 0xFF] (t_b52 place_nontrivial_free) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x2B, 0xFF, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_nontrivial_free.pc code 177) 0xffffff2b (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_nontrivial_free.pc code 177) 0xffffff2b (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 58) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_nontrivial_free.blockAddr code 41) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b53_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 178) (movR64M64Effect (π.pc code 178) 6 (.sib 8 (some 2) 3 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 8, .gpr 2] []) (.reg (.gpr 6))) #v[8, 2]
    (.letOp (n := 56) (.exec (π.pc code 178) (ForAllInputs (DataLoadPre (π.pc code 178) (fun s => AddrMode.addr (.sib 8 (some 2) 3 (.d8 0x50)) s ((π.pc code 178) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 178) 6 (.sib 8 (some 2) 3 (.d8 0x50))) (Reg.operands [.gpr 8, .gpr 2] [])) #v[8, 2]
    (.nil))

theorem instr_b53_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 53)) (place_nontrivial_free.pc code 178)
      [0x49, 0x8B, 0x74, 0xD0, 0x50] (o_b53_0 place_nontrivial_free)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 179) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 178) (ForAllInputs (DataLoadPre (place_nontrivial_free.pc code 178) (fun s => AddrMode.addr (.sib 8 (some 2) 3 (.d8 0x50)) s ((place_nontrivial_free.pc code 178) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (place_nontrivial_free.pc code 178) 6 (.sib 8 (some 2) 3 (.d8 0x50)))
      [.gpr 8, .gpr 2] [] [.reg 6, .rip] :=
    ((movR64M64Effect_footprint (place_nontrivial_free.pc code 178) 6 (.sib 8 (some 2) 3 (.d8 0x50))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x8B, 0x74, 0xD0, 0x50]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_nontrivial_free.pc code 178) 0x49 (by kernel_decide) 6 (.sib 8 (some 2) 3 (.d8 0x50)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_nontrivial_free.pc code 178) 0x49 (by kernel_decide) 6 (.sib 8 (some 2) 3 (.d8 0x50)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 179) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b53_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 179) (testR64R64Effect (π.pc code 179) 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 179) (fun s => s.RIP = (π.pc code 179)) (testR64R64Effect (π.pc code 179) 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[55, 55]
    (.nil))

theorem instr_b53_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 179)
      [0x48, 0x85, 0xF6] (o_b53_1 place_nontrivial_free)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 180) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 179) (fun s => s.RIP = (place_nontrivial_free.pc code 179)) (testR64R64Effect (place_nontrivial_free.pc code 179) 6 6)
      [.gpr 6, .gpr 6] [] [.flags, .rip] :=
    ((testR64R64Effect_footprint (place_nontrivial_free.pc code 179) 6 6).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x85, 0xF6]) f1
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step (place_nontrivial_free.pc code 179) 0x48 0xf6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact (place_nontrivial_free.pc code 179) 0x48 0xf6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 180) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b53 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 42, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 54, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b53 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_nontrivial_free ctx (ir place_nontrivial_free)) rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 180)
      [0x0F, 0x84, 0x2D, 0xFF, 0xFF, 0xFF] (t_b53 place_nontrivial_free) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x2D, 0xFF, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place_nontrivial_free.pc code 180) 4 0xffffff2d))
    (fun _ => (jcc_rel32_effect_exact (place_nontrivial_free.pc code 180) 4 0xffffff2d))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_nontrivial_free.blockAddr code 42) (fall := place_nontrivial_free.blockAddr code 54) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b54_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 181) (movR32M32LowEffect (π.pc code 181) 0 (.base 6 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 181) (ForAllInputs (DataLoadPre (π.pc code 181) (fun s => AddrMode.addr (.base 6 (.d8 0x18)) s ((π.pc code 181) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 181) 0 (.base 6 (.d8 0x18))) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b54_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 54)) (place_nontrivial_free.pc code 181)
      [0x8B, 0x46, 0x18] (o_b54_0 place_nontrivial_free)
      rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 182) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 181) (ForAllInputs (DataLoadPre (place_nontrivial_free.pc code 181) (fun s => AddrMode.addr (.base 6 (.d8 0x18)) s ((place_nontrivial_free.pc code 181) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (place_nontrivial_free.pc code 181) 0 (.base 6 (.d8 0x18)))
      [.gpr 6] [] [.reg 0, .rip] :=
    ((movR32M32LowEffect_footprint (place_nontrivial_free.pc code 181) 0 (.base 6 (.d8 0x18))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x46, 0x18]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place_nontrivial_free.pc code 181) 0 (.base 6 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place_nontrivial_free.pc code 181) 0 (.base 6 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 182) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b54_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 182) (testR32R32Effect (π.pc code 182) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 182) (fun s => s.RIP = (π.pc code 182)) (testR32R32Effect (π.pc code 182) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.nil))

theorem instr_b54_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 182)
      [0x85, 0xC0] (o_b54_1 place_nontrivial_free)
      rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 183) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 182) (fun s => s.RIP = (place_nontrivial_free.pc code 182)) (testR32R32Effect (place_nontrivial_free.pc code 182) 2 0 0)
      [.gpr 0, .gpr 0] [] [.flags, .rip] :=
    ((testR32R32Effect_footprint (place_nontrivial_free.pc code 182) 2 0 0).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x85, 0xC0]) f1
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step (place_nontrivial_free.pc code 182) 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact (place_nontrivial_free.pc code 182) 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 183) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b54 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 56, RegMap.args [(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 55, RegMap.args [(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b54 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_nontrivial_free ctx (ir place_nontrivial_free)) rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 183)
      [0x74, 0x01] (t_b54 place_nontrivial_free) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x01])
    (fun _ => (jcc_rel8_effect_step (place_nontrivial_free.pc code 183) 4 0x1))
    (fun _ => (jcc_rel8_effect_exact (place_nontrivial_free.pc code 183) 4 0x1))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_nontrivial_free.blockAddr code 56) (fall := place_nontrivial_free.blockAddr code 55) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b55 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 55)) 55⟩ { target := .local 55, kept := #v[], arity := rfl, guard := none })

noncomputable def o_b56_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 185) (movR64M64Effect (π.pc code 185) 0 (.base 6 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 185) (ForAllInputs (DataLoadPre (π.pc code 185) (fun s => AddrMode.addr (.base 6 (.d8 0x10)) s ((π.pc code 185) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 185) 0 (.base 6 (.d8 0x10))) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b56_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 56)) (place_nontrivial_free.pc code 185)
      [0x48, 0x8B, 0x46, 0x10] (o_b56_0 place_nontrivial_free)
      rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 186) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 185) (ForAllInputs (DataLoadPre (place_nontrivial_free.pc code 185) (fun s => AddrMode.addr (.base 6 (.d8 0x10)) s ((place_nontrivial_free.pc code 185) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (place_nontrivial_free.pc code 185) 0 (.base 6 (.d8 0x10)))
      [.gpr 6] [] [.reg 0, .rip] :=
    ((movR64M64Effect_footprint (place_nontrivial_free.pc code 185) 0 (.base 6 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x46, 0x10]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_nontrivial_free.pc code 185) 0x48 (by kernel_decide) 0 (.base 6 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_nontrivial_free.pc code 185) 0x48 (by kernel_decide) 0 (.base 6 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 186) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b56_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 186) (movR32Imm32Effect (π.pc code 186) 5 7 0x2) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 186) (fun s => s.RIP = (π.pc code 186)) (movR32Imm32Effect (π.pc code 186) 5 7 0x2) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b56_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 186)
      [0xBF, 0x02, 0x00, 0x00, 0x00] (o_b56_1 place_nontrivial_free)
      rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 187) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 186) (fun s => s.RIP = (place_nontrivial_free.pc code 186)) (movR32Imm32Effect (place_nontrivial_free.pc code 186) 5 7 0x2)
      [] [] [.reg 7, .rip] :=
    ((movR32Imm32Effect_footprint (place_nontrivial_free.pc code 186) 5 7 0x2).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBF, 0x02, 0x00, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place_nontrivial_free.pc code 186) 0xbf (by kernel_decide) 0x2) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place_nontrivial_free.pc code 186) 0xbf (by kernel_decide) 0x2) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 187) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b56_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 187) (leaR64Effect (π.pc code 187) 9 (.base 6 (.d8 0x1c))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 6] []) (.reg (.gpr 9))) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 187) (fun s => s.RIP = (π.pc code 187)) (leaR64Effect (π.pc code 187) 9 (.base 6 (.d8 0x1c))) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b56_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 187)
      [0x4C, 0x8D, 0x4E, 0x1C] (o_b56_2 place_nontrivial_free)
      rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 188) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 187) (fun s => s.RIP = (place_nontrivial_free.pc code 187)) (leaR64Effect (place_nontrivial_free.pc code 187) 9 (.base 6 (.d8 0x1c)))
      [.gpr 6] [] [.reg 9, .rip] :=
    ((leaR64Effect_footprint (place_nontrivial_free.pc code 187) 9 (.base 6 (.d8 0x1c))).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8D, 0x4E, 0x1C]) f2
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_nontrivial_free.pc code 187) 0x4c (by kernel_decide) 1 (.base 6 (.d8 0x1c)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_nontrivial_free.pc code 187) 0x4c (by kernel_decide) 1 (.base 6 (.d8 0x1c)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 188) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b56_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 188) (movzxR32M8Effect (π.pc code 188) 4 1 (.base 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 188) (ForAllInputs (DataLoadPre (π.pc code 188) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 188) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 188) 4 1 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b56_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 188)
      [0x0F, 0xB6, 0x48, 0x08] (o_b56_3 place_nontrivial_free)
      rmap%[(0, 55), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 189) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 188) (ForAllInputs (DataLoadPre (place_nontrivial_free.pc code 188) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((place_nontrivial_free.pc code 188) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (place_nontrivial_free.pc code 188) 4 1 (.base 0 (.d8 0x8)))
      [.gpr 0] [] [.reg 1, .rip] :=
    ((movzxR32M8Effect_footprint (place_nontrivial_free.pc code 188) 4 1 (.base 0 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0xB6, 0x48, 0x08]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movzx_r32_m8_effect_step_data (place_nontrivial_free.pc code 188) 1 (.base 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movzx_r32_m8_effect_exact_data (place_nontrivial_free.pc code 188) 1 (.base 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 55), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 189) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b56_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 189) (shlR32ClEffect (π.pc code 189) 2 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[57, 61]
    (.letOp (n := 64) (.exec (π.pc code 189) (fun s => s.RIP = (π.pc code 189)) (shlR32ClEffect (π.pc code 189) 2 7) (Reg.operands [.gpr 7, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57, 61]
    (.nil))

theorem instr_b56_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 55), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 189)
      [0xD3, 0xE7] (o_b56_4 place_nontrivial_free)
      rmap%[(0, 55), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 63), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 190) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 189) (fun s => s.RIP = (place_nontrivial_free.pc code 189)) (shlR32ClEffect (place_nontrivial_free.pc code 189) 2 7)
      [.gpr 7, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 7, .flags, .rip] :=
    ((shlR32ClEffect_footprint (place_nontrivial_free.pc code 189) 2 7).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xD3, 0xE7]) f4
    (fun tsc pf => (StepEffectAt.of_model (shl_r32_cl_effect_step (place_nontrivial_free.pc code 189) 0xe7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r32_cl_effect_exact (place_nontrivial_free.pc code 189) 0xe7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 55), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 63), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 190) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b56_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 190) (leaR32Effect (π.pc code 190) 4 10 (.base 7 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 7] []) (.reg (.gpr 10))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 190) (fun s => s.RIP = (π.pc code 190)) (leaR32Effect (π.pc code 190) 4 10 (.base 7 (.d8 0xff))) (Reg.operands [.gpr 7] [])) #v[63]
    (.nil))

theorem instr_b56_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 55), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 63), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 190)
      [0x44, 0x8D, 0x57, 0xFF] (o_b56_5 place_nontrivial_free)
      rmap%[(0, 55), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 63), (8, 8), (9, 59), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 191) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 190) (fun s => s.RIP = (place_nontrivial_free.pc code 190)) (leaR32Effect (place_nontrivial_free.pc code 190) 4 10 (.base 7 (.d8 0xff)))
      [.gpr 7] [] [.reg 10, .rip] :=
    ((leaR32Effect_footprint (place_nontrivial_free.pc code 190) 4 10 (.base 7 (.d8 0xff))).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8D, 0x57, 0xFF]) f5
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place_nontrivial_free.pc code 190) 0x44 (by kernel_decide) 2 (.base 7 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place_nontrivial_free.pc code 190) 0x44 (by kernel_decide) 2 (.base 7 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 55), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 63), (8, 8), (9, 59), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 191) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b56 (π : Placement) : Body LinuxUser.KernelData 67 :=
  .letOp (n := 67) (.out (π.pc code 191) (negR32Effect (π.pc code 191) 2 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 191) (fun s => s.RIP = (π.pc code 191)) (negR32Effect (π.pc code 191) 2 7) (Reg.operands [.gpr 7] [])) #v[63]
    (.terminate (.br ⟨.local 57, RegMap.args [(0, 55), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 67), (8, 8), (9, 59), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))

theorem last_b56 (cm blockCode : CodeMap) :
    InstrLast (n := 67) engineMachine cm blockCode (ReachedV engineMachine cm code place_nontrivial_free ctx (ir place_nontrivial_free)) rmap%[(0, 55), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 63), (8, 8), (9, 59), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 191)
      [0xF7, 0xDF] (t_b56 place_nontrivial_free) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 191) (fun s => s.RIP = (place_nontrivial_free.pc code 191)) (negR32Effect (place_nontrivial_free.pc code 191) 2 7)
      [.gpr 7] [] [.reg 7, .flags, .rip] :=
    ((negR32Effect_footprint (place_nontrivial_free.pc code 191) 2 7).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF7, 0xDF]) f6
    (fun tsc pf => (StepEffectAt.of_model (neg_r32_effect_step (place_nontrivial_free.pc code 191) 0xdf (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (neg_r32_effect_exact (place_nontrivial_free.pc code 191) 0xdf (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 67) (InstrLastInside.out (n := 67) f6 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 68) (ρ' := rmap%[(0, 55), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 67), (8, 8), (9, 59), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_nontrivial_free.pc code 192)) f6 r6 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 69) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b57_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 192) (movR32M32LowEffect (π.pc code 192) 2 (.base 6 (.d8 0x1c))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 192) (ForAllInputs (DataLoadPre (π.pc code 192) (fun s => AddrMode.addr (.base 6 (.d8 0x1c)) s ((π.pc code 192) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 192) 2 (.base 6 (.d8 0x1c))) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b57_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 57)) (place_nontrivial_free.pc code 192)
      [0x8B, 0x56, 0x1C] (o_b57_0 place_nontrivial_free)
      rmap%[(2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 193) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 192) (ForAllInputs (DataLoadPre (place_nontrivial_free.pc code 192) (fun s => AddrMode.addr (.base 6 (.d8 0x1c)) s ((place_nontrivial_free.pc code 192) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (place_nontrivial_free.pc code 192) 2 (.base 6 (.d8 0x1c)))
      [.gpr 6] [] [.reg 2, .rip] :=
    ((movR32M32LowEffect_footprint (place_nontrivial_free.pc code 192) 2 (.base 6 (.d8 0x1c))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x56, 0x1C]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place_nontrivial_free.pc code 192) 2 (.base 6 (.d8 0x1c)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place_nontrivial_free.pc code 192) 2 (.base 6 (.d8 0x1c)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 193) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b57_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 193) (movR32R32Effect (π.pc code 193) 2 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 193) (fun s => s.RIP = (π.pc code 193)) (movR32R32Effect (π.pc code 193) 2 1 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.nil))

theorem instr_b57_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 193)
      [0x89, 0xD1] (o_b57_1 place_nontrivial_free)
      rmap%[(1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 194) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 193) (fun s => s.RIP = (place_nontrivial_free.pc code 193)) (movR32R32Effect (place_nontrivial_free.pc code 193) 2 1 2)
      [.gpr 2] [] [.reg 1, .rip] :=
    ((movR32R32Effect_footprint (place_nontrivial_free.pc code 193) 2 1 2).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xD1]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place_nontrivial_free.pc code 193) 0xd1 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place_nontrivial_free.pc code 193) 0xd1 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 194) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b57_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 194) (movR32R32Effect (π.pc code 194) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 194) (fun s => s.RIP = (π.pc code 194)) (movR32R32Effect (π.pc code 194) 2 0 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.nil))

theorem instr_b57_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 194)
      [0x89, 0xD0] (o_b57_2 place_nontrivial_free)
      rmap%[(0, 59), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 195) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 194) (fun s => s.RIP = (place_nontrivial_free.pc code 194)) (movR32R32Effect (place_nontrivial_free.pc code 194) 2 0 2)
      [.gpr 2] [] [.reg 0, .rip] :=
    ((movR32R32Effect_footprint (place_nontrivial_free.pc code 194) 2 0 2).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xD0]) f2
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place_nontrivial_free.pc code 194) 0xd0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place_nontrivial_free.pc code 194) 0xd0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 59), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 195) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b57_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 195) (andR32R32Effect (π.pc code 195) 2 1 7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 7] []) (.reg (.gpr 1))) #v[57, 7]
    (.letOp (n := 62) (.exec (π.pc code 195) (fun s => s.RIP = (π.pc code 195)) (andR32R32Effect (π.pc code 195) 2 1 7) (Reg.operands [.gpr 1, .gpr 7] [])) #v[57, 7]
    (.nil))

theorem instr_b57_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 59), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 195)
      [0x21, 0xF9] (o_b57_3 place_nontrivial_free)
      rmap%[(0, 59), (1, 61), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 196) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 195) (fun s => s.RIP = (place_nontrivial_free.pc code 195)) (andR32R32Effect (place_nontrivial_free.pc code 195) 2 1 7)
      [.gpr 1, .gpr 7] [] [.reg 1, .flags, .rip] :=
    ((andR32R32Effect_footprint (place_nontrivial_free.pc code 195) 2 1 7).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x21, 0xF9]) f3
    (fun tsc pf => (StepEffectAt.of_model (and_r32_r32_effect_step (place_nontrivial_free.pc code 195) 0xf9 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_r32_effect_exact (place_nontrivial_free.pc code 195) 0xf9 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 59), (1, 61), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 196) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b57_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 196) (cmpxchgMRAtEffect (π.pc code 196) 5 32 1 (.base 9 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1, .gpr 0, .gpr 9] []) (.reg (.gpr 0))) #v[61, 59, 9]
    (.letOp (n := 64) (.exec (π.pc code 196) (ForAllInputs (DataLockedRmwPre (π.pc code 196) (fun s => AddrMode.addr (.base 9 .none) s ((π.pc code 196) + BitVec.ofNat 64 5)) 4)) (cmpxchgMRAtEffect (π.pc code 196) 5 32 1 (.base 9 .none)) (Reg.operands [.gpr 1, .gpr 0, .gpr 9] [])) #v[61, 59, 9]
    (.nil))

theorem instr_b57_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 59), (1, 61), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 196)
      [0xF0, 0x41, 0x0F, 0xB1, 0x09] (o_b57_4 place_nontrivial_free)
      rmap%[(0, 63), (1, 61), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 197) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 196) (ForAllInputs (DataLockedRmwPre (place_nontrivial_free.pc code 196) (fun s => AddrMode.addr (.base 9 .none) s ((place_nontrivial_free.pc code 196) + BitVec.ofNat 64 5)) 4)) (cmpxchgMRAtEffect (place_nontrivial_free.pc code 196) 5 32 1 (.base 9 .none))
      [.gpr 1, .gpr 0, .gpr 9] [] [.reg 0, .flags, .rip] :=
    ((cmpxchgMRAtEffect32_footprint (place_nontrivial_free.pc code 196) 5 1 (.base 9 .none)).facts (ForAllInputs.lockedRmw_of_addr rfl))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF0, 0x41, 0x0F, 0xB1, 0x09]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmpxchg_lock_m32_r32_rex_at_effect_step_data (place_nontrivial_free.pc code 196) 0x41 (by kernel_decide) 1 (.base 9 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmpxchg_lock_m32_r32_rex_at_effect_exact_data (place_nontrivial_free.pc code 196) 0x41 (by kernel_decide) 1 (.base 9 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 63), (1, 61), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 197) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b57_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 197) (cmpR32R32Effect (π.pc code 197) 2 2 0) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 0] []) (.flag .ZF)) #v[55, 63]
    (.letOp (n := 66) (.exec (π.pc code 197) (fun s => s.RIP = (π.pc code 197)) (cmpR32R32Effect (π.pc code 197) 2 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[55, 63]
    (.nil))

theorem instr_b57_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 63), (1, 61), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 197)
      [0x39, 0xC2] (o_b57_5 place_nontrivial_free)
      rmap%[(0, 63), (1, 61), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 198) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 197) (fun s => s.RIP = (place_nontrivial_free.pc code 197)) (cmpR32R32Effect (place_nontrivial_free.pc code 197) 2 2 0)
      [.gpr 2, .gpr 0] [] [.flags, .rip] :=
    ((cmpR32R32Effect_footprint (place_nontrivial_free.pc code 197) 2 2 0).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x39, 0xC2]) f5
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_effect_step (place_nontrivial_free.pc code 197) 0xc2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_effect_exact (place_nontrivial_free.pc code 197) 0xc2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 63), (1, 61), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 198) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b57 (_π : Placement) : Body LinuxUser.KernelData 67 :=
  .letOp (n := 67) (.pure (condOp 5)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 57, RegMap.args [(0, 63), (1, 61), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 58, RegMap.args [(0, 63), (1, 61), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))

theorem last_b57 (cm blockCode : CodeMap) :
    InstrLast (n := 67) engineMachine cm blockCode (ReachedV engineMachine cm code place_nontrivial_free ctx (ir place_nontrivial_free)) rmap%[(0, 63), (1, 61), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 198)
      [0x75, 0xEE] (t_b57 place_nontrivial_free) := by
  have r6 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0xEE])
    (fun _ => (jcc_rel8_effect_step (place_nontrivial_free.pc code 198) 5 0xee))
    (fun _ => (jcc_rel8_effect_exact (place_nontrivial_free.pc code 198) 5 0xee))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 67) r6 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_nontrivial_free.blockAddr code 57) (fall := place_nontrivial_free.blockAddr code 58) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b58_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 199) (andR32R32Effect (π.pc code 199) 3 10 2) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10, .gpr 2] []) (.reg (.gpr 10))) #v[10, 2]
    (.letOp (n := 56) (.exec (π.pc code 199) (fun s => s.RIP = (π.pc code 199)) (andR32R32Effect (π.pc code 199) 3 10 2) (Reg.operands [.gpr 10, .gpr 2] [])) #v[10, 2]
    (.nil))

theorem instr_b58_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 58)) (place_nontrivial_free.pc code 199)
      [0x41, 0x21, 0xD2] (o_b58_0 place_nontrivial_free)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 200) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 199) (fun s => s.RIP = (place_nontrivial_free.pc code 199)) (andR32R32Effect (place_nontrivial_free.pc code 199) 3 10 2)
      [.gpr 10, .gpr 2] [] [.reg 10, .flags, .rip] :=
    ((andR32R32Effect_footprint (place_nontrivial_free.pc code 199) 3 10 2).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x21, 0xD2]) f0
    (fun tsc pf => (StepEffectAt.of_model (and_r32_r32_rex_effect_step (place_nontrivial_free.pc code 199) 0x41 0xd2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_r32_rex_effect_exact (place_nontrivial_free.pc code 199) 0x41 0xd2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 200) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b58_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 200) (ForAllInputs (DataStorePre (π.pc code 200) (fun s => AddrMode.addr (.base 6 (.d8 0x18)) s ((π.pc code 200) + BitVec.ofNat 64 4)) 4)) (movM32R32Effect (π.pc code 200) 10 (.base 6 (.d8 0x18))) (Reg.operands [.gpr 10, .gpr 6] [])) #v[55, 6]
    (.nil)

theorem instr_b58_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 200)
      [0x44, 0x89, 0x56, 0x18] (o_b58_1 place_nontrivial_free)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 201) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 200) (ForAllInputs (DataStorePre (place_nontrivial_free.pc code 200) (fun s => AddrMode.addr (.base 6 (.d8 0x18)) s ((place_nontrivial_free.pc code 200) + BitVec.ofNat 64 4)) 4)) (movM32R32Effect (place_nontrivial_free.pc code 200) 10 (.base 6 (.d8 0x18)))
      [.gpr 10, .gpr 6] [] [.rip] :=
    ((movM32R32Effect_footprint (place_nontrivial_free.pc code 200) 10 (.base 6 (.d8 0x18))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0x56, 0x18]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_effect_step_data (place_nontrivial_free.pc code 200) 0x44 (by kernel_decide) 2 (.base 6 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_effect_exact_data (place_nontrivial_free.pc code 200) 0x44 (by kernel_decide) 2 (.base 6 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 201) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b58 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .terminate (.br ⟨.local 42, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩)

theorem last_b58 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_nontrivial_free ctx (ir place_nontrivial_free)) rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 201)
      [0xE9, 0xEE, 0xFE, 0xFF, 0xFF] (t_b58 place_nontrivial_free) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xEE, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_nontrivial_free.pc code 201) 0xfffffeee (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_nontrivial_free.pc code 201) 0xfffffeee (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 58) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_nontrivial_free.blockAddr code 42) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b59_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 202) (leaR64Effect (π.pc code 202) 2 (.rip (π.rel32 code 10))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 202) (fun s => s.RIP = (π.pc code 202)) (leaR64Effect (π.pc code 202) 2 (.rip (π.rel32 code 10))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b59_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 59)) (place_nontrivial_free.pc code 202)
      [0x48, 0x8D, 0x15, 0x9D, 0x0F, 0x01, 0x00] (o_b59_0 place_nontrivial_free)
      rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 203) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 202) (fun s => s.RIP = (place_nontrivial_free.pc code 202)) (leaR64Effect (place_nontrivial_free.pc code 202) 2 (.rip (place_nontrivial_free.rel32 code 10)))
      [] [] [.reg 2, .rip] :=
    ((leaR64Effect_footprint (place_nontrivial_free.pc code 202) 2 (.rip (place_nontrivial_free.rel32 code 10))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x15, 0x9D, 0x0F, 0x01, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_nontrivial_free.pc code 202) 0x48 (by kernel_decide) 2 (.rip (place_nontrivial_free.rel32 code 10)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_nontrivial_free.pc code 202) 0x48 (by kernel_decide) 2 (.rip (place_nontrivial_free.rel32 code 10)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 203) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b59_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 203) (leaR64Effect (π.pc code 203) 1 (.base 2 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 203) (fun s => s.RIP = (π.pc code 203)) (leaR64Effect (π.pc code 203) 1 (.base 2 (.d8 0x20))) (Reg.operands [.gpr 2] [])) #v[55]
    (.nil))

theorem instr_b59_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 203)
      [0x48, 0x8D, 0x4A, 0x20] (o_b59_1 place_nontrivial_free)
      rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 204) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 203) (fun s => s.RIP = (place_nontrivial_free.pc code 203)) (leaR64Effect (place_nontrivial_free.pc code 203) 1 (.base 2 (.d8 0x20)))
      [.gpr 2] [] [.reg 1, .rip] :=
    ((leaR64Effect_footprint (place_nontrivial_free.pc code 203) 1 (.base 2 (.d8 0x20))).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x4A, 0x20]) f1
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_nontrivial_free.pc code 203) 0x48 (by kernel_decide) 1 (.base 2 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_nontrivial_free.pc code 203) 0x48 (by kernel_decide) 1 (.base 2 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 204) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b59 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .terminate (.br ⟨.local 61, RegMap.args [(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)

theorem last_b59 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_nontrivial_free ctx (ir place_nontrivial_free)) rmap%[(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 204)
      [0xEB, 0x12] (t_b59 place_nontrivial_free) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x12])
    (fun hl => (jmp_rel8_effect_step_data (place_nontrivial_free.pc code 204) 0x12 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_nontrivial_free.pc code 204) 0x12 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 59) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_nontrivial_free.blockAddr code 61) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b60_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 205) (ForAllInputs (DataStorePre (π.pc code 205) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 205) + BitVec.ofNat 64 3)) 1)) (movM8Imm8Effect (π.pc code 205) (.base 2 .none) 0x0) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil)

theorem instr_b60_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 60)) (place_nontrivial_free.pc code 205)
      [0xC6, 0x02, 0x00] (o_b60_0 place_nontrivial_free)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 206) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 205) (ForAllInputs (DataStorePre (place_nontrivial_free.pc code 205) (fun s => AddrMode.addr (.base 2 .none) s ((place_nontrivial_free.pc code 205) + BitVec.ofNat 64 3)) 1)) (movM8Imm8Effect (place_nontrivial_free.pc code 205) (.base 2 .none) 0x0)
      [.gpr 2] [] [.rip] :=
    ((movM8Imm8Effect_footprint (place_nontrivial_free.pc code 205) (.base 2 .none) 0x0).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC6, 0x02, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data (place_nontrivial_free.pc code 205) (.base 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data (place_nontrivial_free.pc code 205) (.base 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 206) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b60_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 206) (addR64Imm8Effect (π.pc code 206) 2 0x2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 206) (fun s => s.RIP = (π.pc code 206)) (addR64Imm8Effect (π.pc code 206) 2 0x2) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b60_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 206)
      [0x48, 0x83, 0xC2, 0x02] (o_b60_1 place_nontrivial_free)
      rmap%[(0, 0), (1, 1), (2, 56), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 207) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 206) (fun s => s.RIP = (place_nontrivial_free.pc code 206)) (addR64Imm8Effect (place_nontrivial_free.pc code 206) 2 0x2)
      [.gpr 2] [] [.reg 2, .flags, .rip] :=
    ((addR64Imm8Effect_footprint (place_nontrivial_free.pc code 206) 2 0x2).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xC2, 0x02]) f1
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step (place_nontrivial_free.pc code 206) 0x48 0xc2 0x2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact (place_nontrivial_free.pc code 206) 0x48 0xc2 0x2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 56), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 207) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b60 (π : Placement) : Body LinuxUser.KernelData 58 :=
  .letOp (n := 58) (.exec (π.pc code 207) (ForAllInputs (DataStorePre (π.pc code 207) (fun s => AddrMode.addr (.base 2 (.d8 0xff)) s ((π.pc code 207) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 207) (.base 2 (.d8 0xff)) 0x0) (Reg.operands [.gpr 2] [])) #v[56]
    (.terminate (.br ⟨.local 61, RegMap.args [(0, 0), (1, 1), (2, 56), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩))

theorem last_b60 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_nontrivial_free ctx (ir place_nontrivial_free)) rmap%[(0, 0), (1, 1), (2, 56), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 207)
      [0xC6, 0x42, 0xFF, 0x00] (t_b60 place_nontrivial_free) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 207) (ForAllInputs (DataStorePre (place_nontrivial_free.pc code 207) (fun s => AddrMode.addr (.base 2 (.d8 0xff)) s ((place_nontrivial_free.pc code 207) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (place_nontrivial_free.pc code 207) (.base 2 (.d8 0xff)) 0x0)
      [.gpr 2] [] [.rip] :=
    ((movM8Imm8Effect_footprint (place_nontrivial_free.pc code 207) (.base 2 (.d8 0xff)) 0x0).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC6, 0x42, 0xFF, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data (place_nontrivial_free.pc code 207) (.base 2 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data (place_nontrivial_free.pc code 207) (.base 2 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrLast.ofInside (n := 58) (InstrLastInside.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 56), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_nontrivial_free.pc code 208)) f2 r2 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 59) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b61_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 208) (cmpR64R64Effect (π.pc code 208) 2 1) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 1] []) (.flag .ZF)) #v[2, 1]
    (.letOp (n := 56) (.exec (π.pc code 208) (fun s => s.RIP = (π.pc code 208)) (cmpR64R64Effect (π.pc code 208) 2 1) (Reg.operands [.gpr 2, .gpr 1] [])) #v[2, 1]
    (.nil))

theorem instr_b61_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 61)) (place_nontrivial_free.pc code 208)
      [0x48, 0x39, 0xCA] (o_b61_0 place_nontrivial_free)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 209) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 208) (fun s => s.RIP = (place_nontrivial_free.pc code 208)) (cmpR64R64Effect (place_nontrivial_free.pc code 208) 2 1)
      [.gpr 2, .gpr 1] [] [.flags, .rip] :=
    ((cmpR64R64Effect_footprint (place_nontrivial_free.pc code 208) 2 1).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x39, 0xCA]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step (place_nontrivial_free.pc code 208) 0x48 0xca (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact (place_nontrivial_free.pc code 208) 0x48 0xca (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 209) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b61 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 60, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 62, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b61 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_nontrivial_free ctx (ir place_nontrivial_free)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 209)
      [0x75, 0xF0] (t_b61 place_nontrivial_free) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0xF0])
    (fun _ => (jcc_rel8_effect_step (place_nontrivial_free.pc code 209) 5 0xf0))
    (fun _ => (jcc_rel8_effect_exact (place_nontrivial_free.pc code 209) 5 0xf0))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_nontrivial_free.blockAddr code 60) (fall := place_nontrivial_free.blockAddr code 62) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b62_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 210) (movR32Imm32Effect (π.pc code 210) 5 1 0x1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 210) (fun s => s.RIP = (π.pc code 210)) (movR32Imm32Effect (π.pc code 210) 5 1 0x1) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b62_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 62)) (place_nontrivial_free.pc code 210)
      [0xB9, 0x01, 0x00, 0x00, 0x00] (o_b62_0 place_nontrivial_free)
      rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 211) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 210) (fun s => s.RIP = (place_nontrivial_free.pc code 210)) (movR32Imm32Effect (place_nontrivial_free.pc code 210) 5 1 0x1)
      [] [] [.reg 1, .rip] :=
    ((movR32Imm32Effect_footprint (place_nontrivial_free.pc code 210) 5 1 0x1).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xB9, 0x01, 0x00, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place_nontrivial_free.pc code 210) 0xb9 (by kernel_decide) 0x1) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place_nontrivial_free.pc code 210) 0xb9 (by kernel_decide) 0x1) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 211) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b62 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 47, RegMap.args [(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)

theorem last_b62 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_nontrivial_free ctx (ir place_nontrivial_free)) rmap%[(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 211)
      [0xE9, 0x0E, 0xFF, 0xFF, 0xFF] (t_b62 place_nontrivial_free) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x0E, 0xFF, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_nontrivial_free.pc code 211) 0xffffff0e (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_nontrivial_free.pc code 211) 0xffffff0e (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_nontrivial_free.blockAddr code 47) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b63_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 212) (movR64M64Effect (π.pc code 212) 9 (.base 3 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 3] []) (.reg (.gpr 9))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 212) (ForAllInputs (DataLoadPre (π.pc code 212) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((π.pc code 212) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 212) 9 (.base 3 (.d8 0x10))) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b63_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 63)) (place_nontrivial_free.pc code 212)
      [0x4C, 0x8B, 0x4B, 0x10] (o_b63_0 place_nontrivial_free)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 213) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 212) (ForAllInputs (DataLoadPre (place_nontrivial_free.pc code 212) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((place_nontrivial_free.pc code 212) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (place_nontrivial_free.pc code 212) 9 (.base 3 (.d8 0x10)))
      [.gpr 3] [] [.reg 9, .rip] :=
    ((movR64M64Effect_footprint (place_nontrivial_free.pc code 212) 9 (.base 3 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8B, 0x4B, 0x10]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_nontrivial_free.pc code 212) 0x4c (by kernel_decide) 1 (.base 3 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_nontrivial_free.pc code 212) 0x4c (by kernel_decide) 1 (.base 3 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 213) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b63_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 213) (ForAllInputs (DataAlignedStorePre (π.pc code 213) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 213) + BitVec.ofNat 64 4)) 16 16)) (movapsM128XmmEffect (π.pc code 213) 4 0 (.sib 4 none 0 .none)) (Reg.operands [.xmm 0, .gpr 4] [])) #v[23, 4]
    (.nil)

theorem instr_b63_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 213)
      [0x0F, 0x29, 0x04, 0x24] (o_b63_1 place_nontrivial_free)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 214) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 213) (ForAllInputs (DataAlignedStorePre (place_nontrivial_free.pc code 213) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((place_nontrivial_free.pc code 213) + BitVec.ofNat 64 4)) 16 16)) (movapsM128XmmEffect (place_nontrivial_free.pc code 213) 4 0 (.sib 4 none 0 .none))
      [.xmm 0, .gpr 4] [] [.rip] :=
    ((movapsM128XmmEffect_footprint (place_nontrivial_free.pc code 213) 4 0 (.sib 4 none 0 .none)).facts (ForAllInputs.of_stateOf (DataAlignedStorePre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x29, 0x04, 0x24]) f1
    (fun tsc pf => (StepEffectAt.of_sseAlignedStore (fun _ => (movaps_m128_xmm_effect_step_data (place_nontrivial_free.pc code 213) 0 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseAlignedStore (fun _ => (movaps_m128_xmm_effect_exact_data (place_nontrivial_free.pc code 213) 0 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 214) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b63_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 214) (movR64R64Effect (π.pc code 214) 7 9) (EffectPart.reads (.reg (.gpr 7)) [.gpr 9] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 214) (fun s => s.RIP = (π.pc code 214)) (movR64R64Effect (π.pc code 214) 7 9) (Reg.operands [.gpr 9] [])) #v[55]
    (.nil))

theorem instr_b63_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 214)
      [0x4C, 0x89, 0xCF] (o_b63_2 place_nontrivial_free)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 58), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 215) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 214) (fun s => s.RIP = (place_nontrivial_free.pc code 214)) (movR64R64Effect (place_nontrivial_free.pc code 214) 7 9)
      [.gpr 9] [] [.reg 7, .rip] :=
    ((movR64R64Effect_footprint (place_nontrivial_free.pc code 214) 7 9).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xCF]) f2
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_nontrivial_free.pc code 214) 0x4c 0xcf (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_nontrivial_free.pc code 214) 0x4c 0xcf (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 58), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 215) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b63 (π : Placement) : Body LinuxUser.KernelData 60 :=
  .letOp (n := 60) (.out (π.pc code 215) (callEffect (fun _ => (π.sym "get_meta")) (π.pc code 216)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 215) (ForAllInputs (DataPushPre (π.pc code 215))) (callEffect (fun _ => (π.sym "get_meta")) (π.pc code 216)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 62) (.const ⟨64, π.pc code 216⟩) #v[]
    (.terminate (.call ⟨.fn "get_meta", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 60), (5, 5), (6, 6), (7, 58), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ { target := .local 64, kept := #v[], arity := rfl, guard := some (Fin.last 62) }))))

theorem last_b63 (cm blockCode : CodeMap) :
    InstrLast (n := 60) engineMachine cm blockCode (ReachedV engineMachine cm code place_nontrivial_free ctx (ir place_nontrivial_free)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 58), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 215)
      [0xE8, 0xB8, 0xFB, 0xFF, 0xFF] (t_b63 place_nontrivial_free) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 215) (ForAllInputs (DataPushPre (place_nontrivial_free.pc code 215))) (callEffect (fun _ => (place_nontrivial_free.sym "get_meta")) (place_nontrivial_free.pc code 216))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_nontrivial_free.pc code 215) (place_nontrivial_free.sym "get_meta") (place_nontrivial_free.pc code 216)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xB8, 0xFB, 0xFF, 0xFF]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_nontrivial_free.pc code 215) 0xfffffbb8 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_nontrivial_free.pc code 215) 0xfffffbb8 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 60) (InstrLastInside.out (n := 60) f3 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 60), (5, 5), (6, 6), (7, 58), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.sym "get_meta") f3 r3 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 62) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b64_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 216) (movzxR32M8Effect (π.pc code 216) 5 6 (.base 9 (.d8 0xfd))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 9] []) (.reg (.gpr 6))) #v[9]
    (.letOp (n := 56) (.exec (π.pc code 216) (ForAllInputs (DataLoadPre (π.pc code 216) (fun s => AddrMode.addr (.base 9 (.d8 0xfd)) s ((π.pc code 216) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 216) 5 6 (.base 9 (.d8 0xfd))) (Reg.operands [.gpr 9] [])) #v[9]
    (.nil))

theorem instr_b64_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 64)) (place_nontrivial_free.pc code 216)
      [0x41, 0x0F, 0xB6, 0x71, 0xFD] (o_b64_0 place_nontrivial_free)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 217) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 216) (ForAllInputs (DataLoadPre (place_nontrivial_free.pc code 216) (fun s => AddrMode.addr (.base 9 (.d8 0xfd)) s ((place_nontrivial_free.pc code 216) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (place_nontrivial_free.pc code 216) 5 6 (.base 9 (.d8 0xfd)))
      [.gpr 9] [] [.reg 6, .rip] :=
    ((movzxR32M8Effect_footprint (place_nontrivial_free.pc code 216) 5 6 (.base 9 (.d8 0xfd))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x0F, 0xB6, 0x71, 0xFD]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movzx_r32_m8_rex_effect_step_data (place_nontrivial_free.pc code 216) 0x41 (by kernel_decide) 6 (.base 9 (.d8 0xfd)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movzx_r32_m8_rex_effect_exact_data (place_nontrivial_free.pc code 216) 0x41 (by kernel_decide) 6 (.base 9 (.d8 0xfd)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 217) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b64_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 217) (movR64R64Effect (π.pc code 217) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 217) (fun s => s.RIP = (π.pc code 217)) (movR64R64Effect (π.pc code 217) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b64_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 217)
      [0x48, 0x89, 0xC7] (o_b64_1 place_nontrivial_free)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 218) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 217) (fun s => s.RIP = (place_nontrivial_free.pc code 217)) (movR64R64Effect (place_nontrivial_free.pc code 217) 7 0)
      [.gpr 0] [] [.reg 7, .rip] :=
    ((movR64R64Effect_footprint (place_nontrivial_free.pc code 217) 7 0).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xC7]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_nontrivial_free.pc code 217) 0x48 0xc7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_nontrivial_free.pc code 217) 0x48 0xc7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 218) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b64_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 218) (movR64M64Effect (π.pc code 218) 0 (.base 3 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 218) (ForAllInputs (DataLoadPre (π.pc code 218) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((π.pc code 218) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 218) 0 (.base 3 (.d8 0x10))) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b64_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 218)
      [0x48, 0x8B, 0x43, 0x10] (o_b64_2 place_nontrivial_free)
      rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 219) := by
  have f2 := (spec_488B4310 (place_nontrivial_free.pc code 218)).facts
  have r2 := (spec_488B4310 (place_nontrivial_free.pc code 218)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 219) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b64_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 219) (andR32Imm8Effect (π.pc code 219) 3 6 0x1f) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 219) (fun s => s.RIP = (π.pc code 219)) (andR32Imm8Effect (π.pc code 219) 3 6 0x1f) (Reg.operands [.gpr 6] [])) #v[55]
    (.nil))

theorem instr_b64_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 219)
      [0x83, 0xE6, 0x1F] (o_b64_3 place_nontrivial_free)
      rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 220) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 219) (fun s => s.RIP = (place_nontrivial_free.pc code 219)) (andR32Imm8Effect (place_nontrivial_free.pc code 219) 3 6 0x1f)
      [.gpr 6] [] [.reg 6, .flags, .rip] :=
    ((andR32Imm8Effect_footprint (place_nontrivial_free.pc code 219) 3 6 0x1f).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xE6, 0x1F]) f3
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm8_effect_step (place_nontrivial_free.pc code 219) 0xe6 0x1f (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm8_effect_exact (place_nontrivial_free.pc code 219) 0xe6 0x1f (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 220) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b64_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 64 :=
  .letOp (n := 63) (.exec (π.pc code 220) (ForAllInputs (DataStorePre (π.pc code 220) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 220) + BitVec.ofNat 64 7)) 8)) (movM64Imm32Effect (π.pc code 220) (.base 0 .none) 0x0) (Reg.operands [.gpr 0] [])) #v[59]
    (.nil)

theorem instr_b64_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 220)
      [0x48, 0xC7, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b64_4 place_nontrivial_free)
      rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 221) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 220) (ForAllInputs (DataStorePre (place_nontrivial_free.pc code 220) (fun s => AddrMode.addr (.base 0 .none) s ((place_nontrivial_free.pc code 220) + BitVec.ofNat 64 7)) 8)) (movM64Imm32Effect (place_nontrivial_free.pc code 220) (.base 0 .none) 0x0)
      [.gpr 0] [] [.rip] :=
    ((movM64Imm32Effect_footprint (place_nontrivial_free.pc code 220) (.base 0 .none) 0x0).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0xC7, 0x00, 0x00, 0x00, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data (place_nontrivial_free.pc code 220) 0x48 (by kernel_decide) (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data (place_nontrivial_free.pc code 220) 0x48 (by kernel_decide) (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 63) (InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 221) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b64 (π : Placement) : Body LinuxUser.KernelData 64 :=
  .letOp (n := 64) (.out (π.pc code 221) (callEffect (fun _ => (π.sym "nontrivial_free")) (π.pc code 222)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 221) (ForAllInputs (DataPushPre (π.pc code 221))) (callEffect (fun _ => (π.sym "nontrivial_free")) (π.pc code 222)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 66) (.const ⟨64, π.pc code 222⟩) #v[]
    (.terminate (.call ⟨.fn "nontrivial_free", RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 64), (5, 5), (6, 61), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ { target := .local 65, kept := #v[], arity := rfl, guard := some (Fin.last 66) }))))

theorem last_b64 (cm blockCode : CodeMap) :
    InstrLast (n := 64) engineMachine cm blockCode (ReachedV engineMachine cm code place_nontrivial_free ctx (ir place_nontrivial_free)) rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 221)
      [0xE8, 0x9B, 0xFC, 0xFF, 0xFF] (t_b64 place_nontrivial_free) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 221) (ForAllInputs (DataPushPre (place_nontrivial_free.pc code 221))) (callEffect (fun _ => (place_nontrivial_free.sym "nontrivial_free")) (place_nontrivial_free.pc code 222))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_nontrivial_free.pc code 221) (place_nontrivial_free.sym "nontrivial_free") (place_nontrivial_free.pc code 222)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x9B, 0xFC, 0xFF, 0xFF]) f5
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_nontrivial_free.pc code 221) 0xfffffc9b (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_nontrivial_free.pc code 221) 0xfffffc9b (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 64) (InstrLastInside.out (n := 64) f5 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 65) (ρ' := rmap%[(0, 59), (1, 1), (2, 2), (3, 3), (4, 64), (5, 5), (6, 61), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.sym "nontrivial_free") f5 r5 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 66) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b65_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 222) (movdqaXmmM128Effect (π.pc code 222) 5 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 4] []) (.reg (.xmm 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 222) (ForAllInputs (DataAlignedLoadPre (π.pc code 222) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 222) + BitVec.ofNat 64 5)) 16 16)) (movdqaXmmM128Effect (π.pc code 222) 5 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b65_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 65)) (place_nontrivial_free.pc code 222)
      [0x66, 0x0F, 0x6F, 0x04, 0x24] (o_b65_0 place_nontrivial_free)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 223) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 222) (ForAllInputs (DataAlignedLoadPre (place_nontrivial_free.pc code 222) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((place_nontrivial_free.pc code 222) + BitVec.ofNat 64 5)) 16 16)) (movdqaXmmM128Effect (place_nontrivial_free.pc code 222) 5 0 (.sib 4 none 0 .none))
      [.gpr 4] [] [.xmm 0, .rip] :=
    ((movdqaXmmM128Effect_footprint (place_nontrivial_free.pc code 222) 5 0 (.sib 4 none 0 .none)).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x04, 0x24]) f0
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place_nontrivial_free.pc code 222) 0 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place_nontrivial_free.pc code 222) 0 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 223) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b65 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 50, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)

theorem last_b65 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_nontrivial_free ctx (ir place_nontrivial_free)) rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 223)
      [0xE9, 0x06, 0xFF, 0xFF, 0xFF] (t_b65 place_nontrivial_free) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x06, 0xFF, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_nontrivial_free.pc code 223) 0xffffff06 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_nontrivial_free.pc code 223) 0xffffff06 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_nontrivial_free.blockAddr code 50) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b66_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 224) (ForAllInputs (DataStorePre (π.pc code 224) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 224) + BitVec.ofNat 64 3)) 16)) (movupsM128XmmEffect (π.pc code 224) 3 0 (.base 3 .none)) (Reg.operands [.xmm 0, .gpr 3] [])) #v[23, 3]
    (.nil)

theorem instr_b66_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 66)) (place_nontrivial_free.pc code 224)
      [0x0F, 0x11, 0x03] (o_b66_0 place_nontrivial_free)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 225) := by
  have f0 := (spec_0F1103 (place_nontrivial_free.pc code 224)).facts
  have r0 := (spec_0F1103 (place_nontrivial_free.pc code 224)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 225) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b66_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 57 :=
  .letOp (n := 56) (.exec (π.pc code 225) (ForAllInputs (DataStorePre (π.pc code 225) (fun s => AddrMode.addr (.rip (π.rel32 code 13)) s ((π.pc code 225) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 225) 3 (.rip (π.rel32 code 13))) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil)

theorem instr_b66_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 225)
      [0x48, 0x89, 0x1D, 0xF7, 0x0B, 0x01, 0x00] (o_b66_1 place_nontrivial_free)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 226) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 225) (ForAllInputs (DataStorePre (place_nontrivial_free.pc code 225) (fun s => AddrMode.addr (.rip (place_nontrivial_free.rel32 code 13)) s ((place_nontrivial_free.pc code 225) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (place_nontrivial_free.pc code 225) 3 (.rip (place_nontrivial_free.rel32 code 13)))
      [.gpr 3] [] [.rip] :=
    ((movM64R64Effect_footprint (place_nontrivial_free.pc code 225) 3 (.rip (place_nontrivial_free.rel32 code 13))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x1D, 0xF7, 0x0B, 0x01, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_nontrivial_free.pc code 225) 0x48 (by kernel_decide) 3 (.rip (place_nontrivial_free.rel32 code 13)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_nontrivial_free.pc code 225) 0x48 (by kernel_decide) 3 (.rip (place_nontrivial_free.rel32 code 13)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 56) (InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 226) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b66 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)

theorem last_b66 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_nontrivial_free ctx (ir place_nontrivial_free)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 226)
      [0xE9, 0x2C, 0xFD, 0xFF, 0xFF] (t_b66 place_nontrivial_free) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x2C, 0xFD, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_nontrivial_free.pc code 226) 0xfffffd2c (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_nontrivial_free.pc code 226) 0xfffffd2c (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_nontrivial_free.blockAddr code 13) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b67_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 227) (ForAllInputs (DataStorePre (π.pc code 227) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 227) + BitVec.ofNat 64 3)) 16)) (movupsM128XmmEffect (π.pc code 227) 3 0 (.base 3 .none)) (Reg.operands [.xmm 0, .gpr 3] [])) #v[23, 3]
    (.nil)

theorem instr_b67_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 67)) (place_nontrivial_free.pc code 227)
      [0x0F, 0x11, 0x03] (o_b67_0 place_nontrivial_free)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 228) := by
  have f0 := (spec_0F1103 (place_nontrivial_free.pc code 227)).facts
  have r0 := (spec_0F1103 (place_nontrivial_free.pc code 227)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 228) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b67_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 57 :=
  .letOp (n := 56) (.exec (π.pc code 228) (ForAllInputs (DataStorePre (π.pc code 228) (fun s => AddrMode.addr (.sib 8 (some 2) 3 .none) s ((π.pc code 228) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 228) 3 (.sib 8 (some 2) 3 .none)) (Reg.operands [.gpr 3, .gpr 8, .gpr 2] [])) #v[3, 8, 2]
    (.nil)

theorem instr_b67_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 228)
      [0x49, 0x89, 0x1C, 0xD0] (o_b67_1 place_nontrivial_free)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 229) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_nontrivial_free.pc code 228) (ForAllInputs (DataStorePre (place_nontrivial_free.pc code 228) (fun s => AddrMode.addr (.sib 8 (some 2) 3 .none) s ((place_nontrivial_free.pc code 228) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (place_nontrivial_free.pc code 228) 3 (.sib 8 (some 2) 3 .none))
      [.gpr 3, .gpr 8, .gpr 2] [] [.rip] :=
    ((movM64R64Effect_footprint (place_nontrivial_free.pc code 228) 3 (.sib 8 (some 2) 3 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x89, 0x1C, 0xD0]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_nontrivial_free.pc code 228) 0x49 (by kernel_decide) 3 (.sib 8 (some 2) 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_nontrivial_free.pc code 228) 0x49 (by kernel_decide) 3 (.sib 8 (some 2) 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 56) (InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_nontrivial_free.pc code 229) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b67 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 12, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)

theorem last_b67 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_nontrivial_free ctx (ir place_nontrivial_free)) rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_nontrivial_free.pc code 229)
      [0xE9, 0x18, 0xFD, 0xFF, 0xFF] (t_b67 place_nontrivial_free) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x18, 0xFD, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_nontrivial_free.pc code 229) 0xfffffd18 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_nontrivial_free.pc code 229) 0xfffffd18 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_nontrivial_free.blockAddr code 12) (by kernel_rfl) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.nontrivial_free
