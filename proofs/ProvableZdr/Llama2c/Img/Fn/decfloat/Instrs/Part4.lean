/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import LinuxUserProofs.Lift.X87
import ProvableZdr.Llama2c.Img.Fn.decfloat
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cvtsi2sd
import X86Proofs.Lift.Generated.Footprints.Div
import X86Proofs.Lift.Generated.Footprints.Idiv
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsd
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Mul
import X86Proofs.Lift.Generated.Footprints.Mulsd
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Sar
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Sections
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.decfloat

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_660FEFC0 (p : BitVec 64) :
    EngineSpec p [0x66, 0x0F, 0xEF, 0xC0] (fun s => s.RIP = p) (pxorXmmXmmEffect p 4 0 0)
      [.xmm 0, .xmm 0] [] [.xmm 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xEF, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_sse2 (pxor_xmm_xmm_effect_step p 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pxor_xmm_xmm_effect_exact p 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((pxorXmmXmmEffect_footprint p 4 0 0).facts pre_rip)

private theorem spec_89448C60 (p : BitVec 64) :
    EngineSpec p [0x89, 0x44, 0x8C, 0x60] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s (p + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect p 0 (.sib 4 (some 1) 2 (.d8 0x60)))
      [.gpr 0, .gpr 4, .gpr 1] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x44, 0x8C, 0x60]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data p 0 (.sib 4 (some 1) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data p 0 (.sib 4 (some 1) 2 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32LowEffect_footprint p 0 (.sib 4 (some 1) 2 (.d8 0x60))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_8B442460 (p : BitVec 64) :
    EngineSpec p [0x8B, 0x44, 0x24, 0x60] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x60)) s (p + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect p 0 (.sib 4 none 0 (.d8 0x60)))
      [.gpr 4] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x44, 0x24, 0x60]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data p 0 (.sib 4 none 0 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data p 0 (.sib 4 none 0 (.d8 0x60)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32LowEffect_footprint p 0 (.sib 4 none 0 (.d8 0x60))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_48890424 (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0x04, 0x24] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.sib 4 none 0 .none) s (p + BitVec.ofNat 64 4)) 8)) (movM64R64Effect p 0 (.sib 4 none 0 .none))
      [.gpr 0, .gpr 4] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x04, 0x24]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data p 0x48 (by kernel_decide) 0 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data p 0x48 (by kernel_decide) 0 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM64R64Effect_footprint p 0 (.sib 4 none 0 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_31D2 (p : BitVec 64) :
    EngineSpec p [0x31, 0xD2] (fun s => s.RIP = p) (xorR32R32Effect p 2 2 2)
      [] [] [.reg 2, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xD2]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step p 0xd2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact p 0xd2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 2 2).facts pre_rip)

noncomputable def t_b72 (π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.out (π.pc code 240) (callEffect (fun _ => (π.sym "__shlim")) (π.pc code 241)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 240) (ForAllInputs (DataPushPre (π.pc code 240))) (callEffect (fun _ => (π.sym "__shlim")) (π.pc code 241)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 241⟩) #v[]
    (.terminate (.call ⟨.fn "__shlim", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 73, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))

theorem last_b72 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 240)
      [0xE8, 0x95, 0x12, 0x00, 0x00] (t_b72 place_decfloat) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 240) (ForAllInputs (DataPushPre (place_decfloat.pc code 240))) (callEffect (fun _ => (place_decfloat.sym "__shlim")) (place_decfloat.pc code 241))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_decfloat.pc code 240) (place_decfloat.sym "__shlim") (place_decfloat.pc code 241)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x95, 0x12, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_decfloat.pc code 240) 0x1295 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_decfloat.pc code 240) 0x1295 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 59) (InstrLastInside.out (n := 59) f2 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.sym "__shlim") f2 r2 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 61) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def t_b73 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 241)

theorem last_b73 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 73)) (place_decfloat.pc code 241)
      [0xD9, 0xEE] (t_b73 place_decfloat) :=
  InstrLast.cut

noncomputable def o_b74_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 242) (pxorXmmXmmEffect (π.pc code 242) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 56) (.exec (π.pc code 242) (fun s => s.RIP = (π.pc code 242)) (pxorXmmXmmEffect (π.pc code 242) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.nil))

theorem instr_b74_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 74)) (place_decfloat.pc code 242)
      [0x66, 0x0F, 0xEF, 0xC9] (o_b74_0 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 243) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 242) (fun s => s.RIP = (place_decfloat.pc code 242)) (pxorXmmXmmEffect (place_decfloat.pc code 242) 4 1 1)
      [.xmm 1, .xmm 1] [] [.xmm 1, .rip] :=
    ((pxorXmmXmmEffect_footprint (place_decfloat.pc code 242) 4 1 1).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xEF, 0xC9]) f0
    (fun tsc pf => (StepEffectAt.of_sse2 (pxor_xmm_xmm_effect_step (place_decfloat.pc code 242) 0xc9 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pxor_xmm_xmm_effect_exact (place_decfloat.pc code 242) 0xc9 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 243) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b74_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 243) (pxorXmmXmmEffect (π.pc code 243) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 58) (.exec (π.pc code 243) (fun s => s.RIP = (π.pc code 243)) (pxorXmmXmmEffect (π.pc code 243) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.nil))

theorem instr_b74_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 243)
      [0x66, 0x0F, 0xEF, 0xC0] (o_b74_1 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 57), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 244) := by
  have f1 := (spec_660FEFC0 (place_decfloat.pc code 243)).facts
  have r1 := (spec_660FEFC0 (place_decfloat.pc code 243)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 57), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 244) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b74_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 62 :=
  .letOp (n := 59) (.out (π.pc code 244) (cvtsi2sdXmmM32Effect (π.pc code 244) 6 1 (.sib 4 none 0 (.d8 0x54))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr, .gpr 4] []) (.reg (.mxcsr))) #v[55, 39, 4]
    (.letOp (n := 60) (.out (π.pc code 244) (cvtsi2sdXmmM32Effect (π.pc code 244) 6 1 (.sib 4 none 0 (.d8 0x54))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr, .gpr 4] []) (.reg (.xmm 1))) #v[55, 39, 4]
    (.letOp (n := 61) (.exec (π.pc code 244) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 244) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x54)) s ((π.pc code 244) + BitVec.ofNat 64 6)) 4))) (cvtsi2sdXmmM32Effect (π.pc code 244) 6 1 (.sib 4 none 0 (.d8 0x54))) (Reg.operands [.xmm 1, .mxcsr, .gpr 4] [])) #v[55, 39, 4]
    (.nil)))

theorem instr_b74_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 57), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 244)
      [0xF2, 0x0F, 0x2A, 0x4C, 0x24, 0x54] (o_b74_2 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 57), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 245) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 244) (FpMasked (ForAllInputs (DataLoadPre (place_decfloat.pc code 244) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x54)) s ((place_decfloat.pc code 244) + BitVec.ofNat 64 6)) 4))) (cvtsi2sdXmmM32Effect (place_decfloat.pc code 244) 6 1 (.sib 4 none 0 (.d8 0x54)))
      [.xmm 1, .mxcsr, .gpr 4] [] [.mxcsr, .xmm 1, .rip] :=
    ((cvtsi2sdXmmM32Effect_footprint (place_decfloat.pc code 244) 6 1 (.sib 4 none 0 (.d8 0x54))).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x2A, 0x4C, 0x24, 0x54]) f2
    (fun tsc pf => (StepEffectAt.of_fp fpSse2LoadPre (cvtsi2sd_xmm_m32_effect_step_data (place_decfloat.pc code 244) 1 (.sib 4 none 0 (.d8 0x54)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) cvtsi2sdXmmM32Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2LoadPre (cvtsi2sd_xmm_m32_effect_exact_data (place_decfloat.pc code 244) 1 (.sib 4 none 0 (.d8 0x54)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) cvtsi2sdXmmM32Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 60) f2 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 57), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 245) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b74_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 65 :=
  .letOp (n := 62) (.out (π.pc code 245) (mulsdXmmXmmEffect (π.pc code 245) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[60, 57, 59]
    (.letOp (n := 63) (.out (π.pc code 245) (mulsdXmmXmmEffect (π.pc code 245) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[60, 57, 59]
    (.letOp (n := 64) (.exec (π.pc code 245) (FpMasked (fun s => s.RIP = (π.pc code 245))) (mulsdXmmXmmEffect (π.pc code 245) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[60, 57, 59]
    (.nil)))

theorem instr_b74_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 57), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 245)
      [0xF2, 0x0F, 0x59, 0xC8] (o_b74_3 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 57), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 246) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 245) (FpMasked (fun s => s.RIP = (place_decfloat.pc code 245))) (mulsdXmmXmmEffect (place_decfloat.pc code 245) 4 1 0)
      [.xmm 1, .xmm 0, .mxcsr] [] [.mxcsr, .xmm 1, .rip] :=
    ((mulsdXmmXmmEffect_footprint (place_decfloat.pc code 245) 4 1 0).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0xC8]) f3
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_step (place_decfloat.pc code 245) 0xc8 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_exact (place_decfloat.pc code 245) 0xc8 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 62) (InstrInsideOn.out (n := 62) f3 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 63) f3 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 57), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 246) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b74_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 66 :=
  .letOp (n := 65) (.exec (π.pc code 246) (ForAllInputs (DataStorePre (π.pc code 246) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 246) + BitVec.ofNat 64 5)) 8)) (movsdM64XmmEffect (π.pc code 246) 5 1 (.sib 4 none 0 .none)) (Reg.operands [.xmm 1, .gpr 4] [])) #v[63, 4]
    (.nil)

theorem instr_b74_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 57), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 246)
      [0xF2, 0x0F, 0x11, 0x0C, 0x24] (o_b74_4 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 57), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 247) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 246) (ForAllInputs (DataStorePre (place_decfloat.pc code 246) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((place_decfloat.pc code 246) + BitVec.ofNat 64 5)) 8)) (movsdM64XmmEffect (place_decfloat.pc code 246) 5 1 (.sib 4 none 0 .none))
      [.xmm 1, .gpr 4] [] [.rip] :=
    ((movsdM64XmmEffect_footprint (place_decfloat.pc code 246) 5 1 (.sib 4 none 0 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x11, 0x0C, 0x24]) f4
    (fun tsc pf => (StepEffectAt.of_sse2Store (fun _ => (movsd_m64_xmm_effect_step_data (place_decfloat.pc code 246) 1 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Store (fun _ => (movsd_m64_xmm_effect_exact_data (place_decfloat.pc code 246) 1 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 65) (InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 57), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 247) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b74 (π : Placement) : Body LinuxUser.KernelData 66 :=
  .letOp (n := 66) (.out (π.pc code 247) (fld64Effect (π.pc code 247) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 0)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 0))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 67) (.out (π.pc code 247) (fld64Effect (π.pc code 247) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 1)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 1))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 68) (.out (π.pc code 247) (fld64Effect (π.pc code 247) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 2)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 2))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 69) (.out (π.pc code 247) (fld64Effect (π.pc code 247) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 3)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 3))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 70) (.out (π.pc code 247) (fld64Effect (π.pc code 247) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 4)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 4))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 71) (.out (π.pc code 247) (fld64Effect (π.pc code 247) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 5)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 5))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 72) (.out (π.pc code 247) (fld64Effect (π.pc code 247) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 6)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 6))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 73) (.out (π.pc code 247) (fld64Effect (π.pc code 247) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 7)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 7))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 74) (.out (π.pc code 247) (fld64Effect (π.pc code 247) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.ftw)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.ftw))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 75) (.out (π.pc code 247) (fld64Effect (π.pc code 247) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fsw)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fsw))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 76) (.exec (π.pc code 247) (X87Guard false (ForAllInputs (DataLoadPre (π.pc code 247) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 247) + BitVec.ofNat 64 3)) 8))) (fld64Effect (π.pc code 247) 3 (.sib 4 none 0 .none)) (Reg.operands [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] [])) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.terminate (.br ⟨.local 75, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 57), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 66), (41, 67), (42, 68), (43, 69), (44, 70), (45, 71), (46, 72), (47, 73), (48, 75), (50, 74), (51, 51), (53, 53), (54, 54)] 77⟩))))))))))))

theorem last_b74 (cm blockCode : CodeMap) :
    InstrLast (n := 66) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 57), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 247)
      [0xDD, 0x04, 0x24] (t_b74 place_decfloat) := by
  have x5 : EngineSpec (place_decfloat.pc code 247) [0xDD, 0x04, 0x24] (X87Guard false (ForAllInputs (DataLoadPre (place_decfloat.pc code 247) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((place_decfloat.pc code 247) + BitVec.ofNat 64 3)) 8))) (fld64Effect (place_decfloat.pc code 247) 3 (.sib 4 none 0 .none))
      [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] [] [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .ftw, .fsw, .fcc, .fpuPtr, .rip] :=
    (fld64EngineSpec (place_decfloat.pc code 247) [] (.sib 4 none 0 .none) (by decide) (X87Prefixes.legacy (.sib 4 none 0 .none) rfl rfl) rfl (by decide) (by decide) (by decide))
  refine InstrLast.ofInside (n := 66) (InstrLastInside.out (n := 66) x5.facts (.reg (.fpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 67) x5.facts (.reg (.fpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  refine InstrLastInside.out (n := 68) x5.facts (.reg (.fpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  refine InstrLastInside.out (n := 69) x5.facts (.reg (.fpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  refine InstrLastInside.out (n := 70) x5.facts (.reg (.fpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  refine InstrLastInside.out (n := 71) x5.facts (.reg (.fpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  refine InstrLastInside.out (n := 72) x5.facts (.reg (.fpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  refine InstrLastInside.out (n := 73) x5.facts (.reg (.fpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  refine InstrLastInside.out (n := 74) x5.facts (.reg (.ftw)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  refine InstrLastInside.out (n := 75) x5.facts (.reg (.fsw)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrLastInside.exec (n := 76) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 57), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 66), (41, 67), (42, 68), (43, 69), (44, 70), (45, 71), (46, 72), (47, 73), (48, 75), (50, 74), (51, 51), (53, 53), (54, 54)]) (p' := (place_decfloat.pc code 248)) x5.facts (x5.run cm blockCode) (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 77) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b75_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 248) (addR64Imm32Effect (π.pc code 248) 4 0x2068) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 248) (fun s => s.RIP = (π.pc code 248)) (addR64Imm32Effect (π.pc code 248) 4 0x2068) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b75_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 75)) (place_decfloat.pc code 248)
      [0x48, 0x81, 0xC4, 0x68, 0x20, 0x00, 0x00] (o_b75_0 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 2), (4, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 249) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 248) (fun s => s.RIP = (place_decfloat.pc code 248)) (addR64Imm32Effect (place_decfloat.pc code 248) 4 0x2068)
      [.gpr 4] [] [.reg 4, .flags, .rip] :=
    ((addR64Imm32Effect_footprint (place_decfloat.pc code 248) 4 0x2068).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x81, 0xC4, 0x68, 0x20, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm32_effect_step (place_decfloat.pc code 248) 0x48 0xc4 0x2068 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm32_effect_exact (place_decfloat.pc code 248) 0x48 0xc4 0x2068 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (4, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 249) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b75_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 60 :=
  .letOp (n := 57) (.out (π.pc code 249) (popR64Effect (π.pc code 249) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 249) (popR64Effect (π.pc code 249) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 249) (ForAllInputs (DataPopPre (π.pc code 249))) (popR64Effect (π.pc code 249) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.nil)))

theorem instr_b75_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (4, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 249)
      [0x5B] (o_b75_1 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 250) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 249) (ForAllInputs (DataPopPre (place_decfloat.pc code 249))) (popR64Effect (place_decfloat.pc code 249) 1 3)
      [.gpr 4] [] [.reg 3, .reg 4, .rip] :=
    ((popR64Effect_footprint (place_decfloat.pc code 249) 1 3).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x5B]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data (place_decfloat.pc code 249) 0x5b (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data (place_decfloat.pc code 249) 0x5b (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 58) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 250) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b75_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 63 :=
  .letOp (n := 60) (.out (π.pc code 250) (popR64Effect (π.pc code 250) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 250) (popR64Effect (π.pc code 250) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 250) (ForAllInputs (DataPopPre (π.pc code 250))) (popR64Effect (π.pc code 250) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.nil)))

theorem instr_b75_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 250)
      [0x5D] (o_b75_2 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 61), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 251) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 250) (ForAllInputs (DataPopPre (place_decfloat.pc code 250))) (popR64Effect (place_decfloat.pc code 250) 1 5)
      [.gpr 4] [] [.reg 5, .reg 4, .rip] :=
    ((popR64Effect_footprint (place_decfloat.pc code 250) 1 5).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x5D]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data (place_decfloat.pc code 250) 0x5d (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data (place_decfloat.pc code 250) 0x5d (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f2 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 61) f2 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 61), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 251) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b75_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 66 :=
  .letOp (n := 63) (.out (π.pc code 251) (popR64Effect (π.pc code 251) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 251) (popR64Effect (π.pc code 251) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 251) (ForAllInputs (DataPopPre (π.pc code 251))) (popR64Effect (π.pc code 251) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.nil)))

theorem instr_b75_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 61), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 251)
      [0x41, 0x5C] (o_b75_3 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 64), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 252) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 251) (ForAllInputs (DataPopPre (place_decfloat.pc code 251))) (popR64Effect (place_decfloat.pc code 251) 2 12)
      [.gpr 4] [] [.reg 12, .reg 4, .rip] :=
    ((popR64Effect_footprint (place_decfloat.pc code 251) 2 12).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x5C]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data (place_decfloat.pc code 251) 0x41 0x5c (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data (place_decfloat.pc code 251) 0x41 0x5c (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f3 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 64) f3 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 64), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 252) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b75_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 69 :=
  .letOp (n := 66) (.out (π.pc code 252) (popR64Effect (π.pc code 252) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 252) (popR64Effect (π.pc code 252) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 252) (ForAllInputs (DataPopPre (π.pc code 252))) (popR64Effect (π.pc code 252) 2 13) (Reg.operands [.gpr 4] [])) #v[64]
    (.nil)))

theorem instr_b75_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 64), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 252)
      [0x41, 0x5D] (o_b75_4 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 67), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 253) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 252) (ForAllInputs (DataPopPre (place_decfloat.pc code 252))) (popR64Effect (place_decfloat.pc code 252) 2 13)
      [.gpr 4] [] [.reg 13, .reg 4, .rip] :=
    ((popR64Effect_footprint (place_decfloat.pc code 252) 2 13).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x5D]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data (place_decfloat.pc code 252) 0x41 0x5d (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data (place_decfloat.pc code 252) 0x41 0x5d (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 66) (InstrInsideOn.out (n := 66) f4 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 67) f4 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 67), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 253) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b75_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 72 :=
  .letOp (n := 69) (.out (π.pc code 253) (popR64Effect (π.pc code 253) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 253) (popR64Effect (π.pc code 253) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 253) (ForAllInputs (DataPopPre (π.pc code 253))) (popR64Effect (π.pc code 253) 2 14) (Reg.operands [.gpr 4] [])) #v[67]
    (.nil)))

theorem instr_b75_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 67), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 253)
      [0x41, 0x5E] (o_b75_5 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 70), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 254) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 253) (ForAllInputs (DataPopPre (place_decfloat.pc code 253))) (popR64Effect (place_decfloat.pc code 253) 2 14)
      [.gpr 4] [] [.reg 14, .reg 4, .rip] :=
    ((popR64Effect_footprint (place_decfloat.pc code 253) 2 14).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x5E]) f5
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data (place_decfloat.pc code 253) 0x41 0x5e (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data (place_decfloat.pc code 253) 0x41 0x5e (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f5 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 70) f5 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 70), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 254) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b75_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 72 75 :=
  .letOp (n := 72) (.out (π.pc code 254) (popR64Effect (π.pc code 254) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[70]
    (.letOp (n := 73) (.out (π.pc code 254) (popR64Effect (π.pc code 254) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 254) (ForAllInputs (DataPopPre (π.pc code 254))) (popR64Effect (π.pc code 254) 2 15) (Reg.operands [.gpr 4] [])) #v[70]
    (.nil)))

theorem instr_b75_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 72) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 70), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 254)
      [0x41, 0x5F] (o_b75_6 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 73), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (15, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 255) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 254) (ForAllInputs (DataPopPre (place_decfloat.pc code 254))) (popR64Effect (place_decfloat.pc code 254) 2 15)
      [.gpr 4] [] [.reg 15, .reg 4, .rip] :=
    ((popR64Effect_footprint (place_decfloat.pc code 254) 2 15).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x5F]) f6
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data (place_decfloat.pc code 254) 0x41 0x5f (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data (place_decfloat.pc code 254) 0x41 0x5f (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 72) (InstrInsideOn.out (n := 72) f6 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 73) f6 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 73), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (15, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.pc code 255) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b75 (π : Placement) : Body LinuxUser.KernelData 75 :=
  .letOp (n := 75) (.out (π.pc code 255) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[73]
    (.letOp (n := 76) (.out (π.pc code 255) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[73]
    (.letOp (n := 77) (.exec (π.pc code 255) (ForAllInputs (DataRetPre (π.pc code 255))) (retEffect) (Reg.operands [.gpr 4] [])) #v[73]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 76), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (15, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78) (some ⟨75, by decide⟩)))))

theorem last_b75 (cm blockCode : CodeMap) :
    InstrLast (n := 75) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 73), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (15, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_decfloat.pc code 255)
      [0xC3] (t_b75 place_decfloat) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 255) (ForAllInputs (DataRetPre (place_decfloat.pc code 255))) (retEffect)
      [.gpr 4] [] [.reg 4, .rip] :=
    ((retEffect_footprint (place_decfloat.pc code 255)).facts (ForAllInputs.of_stateOf (DataRetPre.of_stateOf (by lift_reads))))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC3]) f7
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (ret_effect_step_data (place_decfloat.pc code 255))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (ret_effect_exact_data (place_decfloat.pc code 255))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 75) (InstrLastInside.out (n := 75) f7 (.target) trivial (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 76) f7 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact VM.InstrLastInside.ret (n := 77) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 57), (4, 76), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (15, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) f7 r7 (by kernel_decide) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b76 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.out (π.pc code 256) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 257)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 256) (ForAllInputs (DataPushPre (π.pc code 256))) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 257)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 257⟩) #v[]
    (.terminate (.call ⟨.fn "__errno_location", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 77, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

theorem last_b76 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 76)) (place_decfloat.pc code 256)
      [0xE8, 0x1A, 0xFA, 0xFF, 0xFF] (t_b76 place_decfloat) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 256) (ForAllInputs (DataPushPre (place_decfloat.pc code 256))) (callEffect (fun _ => (place_decfloat.sym "__errno_location")) (place_decfloat.pc code 257))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_decfloat.pc code 256) (place_decfloat.sym "__errno_location") (place_decfloat.pc code 257)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x1A, 0xFA, 0xFF, 0xFF]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_decfloat.pc code 256) 0xfffffa1a (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_decfloat.pc code 256) 0xfffffa1a (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 55) (InstrLastInside.out (n := 55) f0 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.sym "__errno_location") f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 57) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def t_b77 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 257)

theorem last_b77 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 77)) (place_decfloat.pc code 257)
      [0xDB, 0x44, 0x24, 0x54] (t_b77 place_decfloat) :=
  InstrLast.cut

noncomputable def t_b78 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.out (π.pc code 258) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 259)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 258) (ForAllInputs (DataPushPre (π.pc code 258))) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 259)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 259⟩) #v[]
    (.terminate (.call ⟨.fn "__errno_location", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 79, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

theorem last_b78 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 78)) (place_decfloat.pc code 258)
      [0xE8, 0xFF, 0xF9, 0xFF, 0xFF] (t_b78 place_decfloat) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 258) (ForAllInputs (DataPushPre (place_decfloat.pc code 258))) (callEffect (fun _ => (place_decfloat.sym "__errno_location")) (place_decfloat.pc code 259))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_decfloat.pc code 258) (place_decfloat.sym "__errno_location") (place_decfloat.pc code 259)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xFF, 0xF9, 0xFF, 0xFF]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_decfloat.pc code 258) 0xfffff9ff (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_decfloat.pc code 258) 0xfffff9ff (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 55) (InstrLastInside.out (n := 55) f0 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_decfloat.sym "__errno_location") f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 57) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def t_b79 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 259)

theorem last_b79 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 79)) (place_decfloat.pc code 259)
      [0xDB, 0x44, 0x24, 0x54] (t_b79 place_decfloat) :=
  InstrLast.cut

noncomputable def o_b80_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 260) (leaR32Effect (π.pc code 260) 3 0 (.sib 0 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 0] []) (.reg (.gpr 0))) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 260) (fun s => s.RIP = (π.pc code 260)) (leaR32Effect (π.pc code 260) 3 0 (.sib 0 (some 0) 2 .none)) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.nil))

theorem instr_b80_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 80)) (place_decfloat.pc code 260)
      [0x8D, 0x04, 0x80] (o_b80_0 place_decfloat)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 261) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 260) (fun s => s.RIP = (place_decfloat.pc code 260)) (leaR32Effect (place_decfloat.pc code 260) 3 0 (.sib 0 (some 0) 2 .none))
      [.gpr 0, .gpr 0] [] [.reg 0, .rip] :=
    ((leaR32Effect_footprint (place_decfloat.pc code 260) 3 0 (.sib 0 (some 0) 2 .none)).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8D, 0x04, 0x80]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_effect_step (place_decfloat.pc code 260) 0 (.sib 0 (some 0) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_effect_exact (place_decfloat.pc code 260) 0 (.sib 0 (some 0) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)]) (p' := place_decfloat.pc code 261) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b80_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 261) (addR32R32Effect (π.pc code 261) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 0] []) (.reg (.gpr 0))) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 261) (fun s => s.RIP = (π.pc code 261)) (addR32R32Effect (π.pc code 261) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.nil))

theorem instr_b80_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 261)
      [0x01, 0xC0] (o_b80_1 place_decfloat)
      rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 262) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 261) (fun s => s.RIP = (place_decfloat.pc code 261)) (addR32R32Effect (place_decfloat.pc code 261) 2 0 0)
      [.gpr 0, .gpr 0] [] [.reg 0, .flags, .rip] :=
    ((addR32R32Effect_footprint (place_decfloat.pc code 261) 2 0 0).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x01, 0xC0]) f1
    (fun tsc pf => (StepEffectAt.of_model (add_r32_r32_effect_step (place_decfloat.pc code 261) 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_r32_effect_exact (place_decfloat.pc code 261) 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)]) (p' := place_decfloat.pc code 262) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b80_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 60 :=
  .letOp (n := 59) (.exec (π.pc code 262) (ForAllInputs (DataStorePre (π.pc code 262) (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s ((π.pc code 262) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 262) 0 (.sib 4 (some 1) 2 (.d8 0x60))) (Reg.operands [.gpr 0, .gpr 4, .gpr 1] [])) #v[57, 4, 1]
    (.nil)

theorem instr_b80_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 262)
      [0x89, 0x44, 0x8C, 0x60] (o_b80_2 place_decfloat)
      rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 263) := by
  have f2 := (spec_89448C60 (place_decfloat.pc code 262)).facts
  have r2 := (spec_89448C60 (place_decfloat.pc code 262)).run cm blockCode
  exact InstrStepOn.ofInside (n := 59) (InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)]) (p' := place_decfloat.pc code 263) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b80 (_π : Placement) : Body LinuxUser.KernelData 60 :=
  .terminate (.br ⟨.local 57, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] 60⟩)

theorem last_b80 (cm blockCode : CodeMap) :
    InstrLast (n := 60) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 263)
      [0xE9, 0x9D, 0xFE, 0xFF, 0xFF] (t_b80 place_decfloat) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x9D, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_decfloat.pc code 263) 0xfffffe9d (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_decfloat.pc code 263) 0xfffffe9d (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 60) r3 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 57) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b81_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 264) (imulR32R32Imm8Effect (π.pc code 264) 3 0 0 0x64) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 264) (fun s => s.RIP = (π.pc code 264)) (imulR32R32Imm8Effect (π.pc code 264) 3 0 0 0x64) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b81_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 81)) (place_decfloat.pc code 264)
      [0x6B, 0xC0, 0x64] (o_b81_0 place_decfloat)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 265) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 264) (fun s => s.RIP = (place_decfloat.pc code 264)) (imulR32R32Imm8Effect (place_decfloat.pc code 264) 3 0 0 0x64)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((imulR32R32Imm8Effect_footprint (place_decfloat.pc code 264) 3 0 0 0x64).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x6B, 0xC0, 0x64]) f0
    (fun tsc pf => (StepEffectAt.of_model (imul_r32_r32_imm8_effect_step (place_decfloat.pc code 264) 0xc0 (by kernel_decide) 0x64) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (imul_r32_r32_imm8_effect_exact (place_decfloat.pc code 264) 0xc0 (by kernel_decide) 0x64) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)]) (p' := place_decfloat.pc code 265) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b81_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 265) (ForAllInputs (DataStorePre (π.pc code 265) (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s ((π.pc code 265) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 265) 0 (.sib 4 (some 1) 2 (.d8 0x60))) (Reg.operands [.gpr 0, .gpr 4, .gpr 1] [])) #v[55, 4, 1]
    (.nil)

theorem instr_b81_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 265)
      [0x89, 0x44, 0x8C, 0x60] (o_b81_1 place_decfloat)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 266) := by
  have f1 := (spec_89448C60 (place_decfloat.pc code 265)).facts
  have r1 := (spec_89448C60 (place_decfloat.pc code 265)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)]) (p' := place_decfloat.pc code 266) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b81 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .terminate (.br ⟨.local 57, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] 58⟩)

theorem last_b81 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 266)
      [0xE9, 0x91, 0xFE, 0xFF, 0xFF] (t_b81 place_decfloat) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x91, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_decfloat.pc code 266) 0xfffffe91 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_decfloat.pc code 266) 0xfffffe91 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 58) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 57) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b82_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 267) (imulR32R32Imm32Effect (π.pc code 267) 6 0 0 0x3e8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 267) (fun s => s.RIP = (π.pc code 267)) (imulR32R32Imm32Effect (π.pc code 267) 6 0 0 0x3e8) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b82_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 82)) (place_decfloat.pc code 267)
      [0x69, 0xC0, 0xE8, 0x03, 0x00, 0x00] (o_b82_0 place_decfloat)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 268) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 267) (fun s => s.RIP = (place_decfloat.pc code 267)) (imulR32R32Imm32Effect (place_decfloat.pc code 267) 6 0 0 0x3e8)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((imulR32R32Imm32Effect_footprint (place_decfloat.pc code 267) 6 0 0 0x3e8).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x69, 0xC0, 0xE8, 0x03, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (imul_r32_r32_imm32_effect_step (place_decfloat.pc code 267) 0xc0 (by kernel_decide) 0x3e8) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (imul_r32_r32_imm32_effect_exact (place_decfloat.pc code 267) 0xc0 (by kernel_decide) 0x3e8) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)]) (p' := place_decfloat.pc code 268) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b82_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 268) (ForAllInputs (DataStorePre (π.pc code 268) (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s ((π.pc code 268) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 268) 0 (.sib 4 (some 1) 2 (.d8 0x60))) (Reg.operands [.gpr 0, .gpr 4, .gpr 1] [])) #v[55, 4, 1]
    (.nil)

theorem instr_b82_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 268)
      [0x89, 0x44, 0x8C, 0x60] (o_b82_1 place_decfloat)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 269) := by
  have f1 := (spec_89448C60 (place_decfloat.pc code 268)).facts
  have r1 := (spec_89448C60 (place_decfloat.pc code 268)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)]) (p' := place_decfloat.pc code 269) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b82 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .terminate (.br ⟨.local 57, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] 58⟩)

theorem last_b82 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 269)
      [0xE9, 0x82, 0xFE, 0xFF, 0xFF] (t_b82 place_decfloat) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x82, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_decfloat.pc code 269) 0xfffffe82 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_decfloat.pc code 269) 0xfffffe82 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 58) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 57) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b83_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 270) (imulR32R32Imm32Effect (π.pc code 270) 6 0 0 0x2710) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 270) (fun s => s.RIP = (π.pc code 270)) (imulR32R32Imm32Effect (π.pc code 270) 6 0 0 0x2710) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b83_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 83)) (place_decfloat.pc code 270)
      [0x69, 0xC0, 0x10, 0x27, 0x00, 0x00] (o_b83_0 place_decfloat)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 271) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 270) (fun s => s.RIP = (place_decfloat.pc code 270)) (imulR32R32Imm32Effect (place_decfloat.pc code 270) 6 0 0 0x2710)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((imulR32R32Imm32Effect_footprint (place_decfloat.pc code 270) 6 0 0 0x2710).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x69, 0xC0, 0x10, 0x27, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (imul_r32_r32_imm32_effect_step (place_decfloat.pc code 270) 0xc0 (by kernel_decide) 0x2710) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (imul_r32_r32_imm32_effect_exact (place_decfloat.pc code 270) 0xc0 (by kernel_decide) 0x2710) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)]) (p' := place_decfloat.pc code 271) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b83_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 271) (ForAllInputs (DataStorePre (π.pc code 271) (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s ((π.pc code 271) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 271) 0 (.sib 4 (some 1) 2 (.d8 0x60))) (Reg.operands [.gpr 0, .gpr 4, .gpr 1] [])) #v[55, 4, 1]
    (.nil)

theorem instr_b83_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 271)
      [0x89, 0x44, 0x8C, 0x60] (o_b83_1 place_decfloat)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 272) := by
  have f1 := (spec_89448C60 (place_decfloat.pc code 271)).facts
  have r1 := (spec_89448C60 (place_decfloat.pc code 271)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)]) (p' := place_decfloat.pc code 272) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b83 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .terminate (.br ⟨.local 57, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] 58⟩)

theorem last_b83 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 272)
      [0xE9, 0x73, 0xFE, 0xFF, 0xFF] (t_b83 place_decfloat) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x73, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_decfloat.pc code 272) 0xfffffe73 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_decfloat.pc code 272) 0xfffffe73 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 58) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 57) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b84_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 273) (imulR32R32Imm32Effect (π.pc code 273) 6 0 0 0x186a0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 273) (fun s => s.RIP = (π.pc code 273)) (imulR32R32Imm32Effect (π.pc code 273) 6 0 0 0x186a0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b84_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 84)) (place_decfloat.pc code 273)
      [0x69, 0xC0, 0xA0, 0x86, 0x01, 0x00] (o_b84_0 place_decfloat)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 274) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 273) (fun s => s.RIP = (place_decfloat.pc code 273)) (imulR32R32Imm32Effect (place_decfloat.pc code 273) 6 0 0 0x186a0)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((imulR32R32Imm32Effect_footprint (place_decfloat.pc code 273) 6 0 0 0x186a0).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x69, 0xC0, 0xA0, 0x86, 0x01, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (imul_r32_r32_imm32_effect_step (place_decfloat.pc code 273) 0xc0 (by kernel_decide) 0x186a0) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (imul_r32_r32_imm32_effect_exact (place_decfloat.pc code 273) 0xc0 (by kernel_decide) 0x186a0) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)]) (p' := place_decfloat.pc code 274) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b84_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 274) (ForAllInputs (DataStorePre (π.pc code 274) (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s ((π.pc code 274) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 274) 0 (.sib 4 (some 1) 2 (.d8 0x60))) (Reg.operands [.gpr 0, .gpr 4, .gpr 1] [])) #v[55, 4, 1]
    (.nil)

theorem instr_b84_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 274)
      [0x89, 0x44, 0x8C, 0x60] (o_b84_1 place_decfloat)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 275) := by
  have f1 := (spec_89448C60 (place_decfloat.pc code 274)).facts
  have r1 := (spec_89448C60 (place_decfloat.pc code 274)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)]) (p' := place_decfloat.pc code 275) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b84 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .terminate (.br ⟨.local 57, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] 58⟩)

theorem last_b84 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 275)
      [0xE9, 0x64, 0xFE, 0xFF, 0xFF] (t_b84 place_decfloat) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x64, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_decfloat.pc code 275) 0xfffffe64 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_decfloat.pc code 275) 0xfffffe64 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 58) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 57) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b85_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 276) (imulR32R32Imm32Effect (π.pc code 276) 6 0 0 0xf4240) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 276) (fun s => s.RIP = (π.pc code 276)) (imulR32R32Imm32Effect (π.pc code 276) 6 0 0 0xf4240) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b85_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 85)) (place_decfloat.pc code 276)
      [0x69, 0xC0, 0x40, 0x42, 0x0F, 0x00] (o_b85_0 place_decfloat)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 277) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 276) (fun s => s.RIP = (place_decfloat.pc code 276)) (imulR32R32Imm32Effect (place_decfloat.pc code 276) 6 0 0 0xf4240)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((imulR32R32Imm32Effect_footprint (place_decfloat.pc code 276) 6 0 0 0xf4240).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x69, 0xC0, 0x40, 0x42, 0x0F, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (imul_r32_r32_imm32_effect_step (place_decfloat.pc code 276) 0xc0 (by kernel_decide) 0xf4240) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (imul_r32_r32_imm32_effect_exact (place_decfloat.pc code 276) 0xc0 (by kernel_decide) 0xf4240) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)]) (p' := place_decfloat.pc code 277) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b85_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 277) (ForAllInputs (DataStorePre (π.pc code 277) (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s ((π.pc code 277) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 277) 0 (.sib 4 (some 1) 2 (.d8 0x60))) (Reg.operands [.gpr 0, .gpr 4, .gpr 1] [])) #v[55, 4, 1]
    (.nil)

theorem instr_b85_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 277)
      [0x89, 0x44, 0x8C, 0x60] (o_b85_1 place_decfloat)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 278) := by
  have f1 := (spec_89448C60 (place_decfloat.pc code 277)).facts
  have r1 := (spec_89448C60 (place_decfloat.pc code 277)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)]) (p' := place_decfloat.pc code 278) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b85 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .terminate (.br ⟨.local 57, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] 58⟩)

theorem last_b85 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 278)
      [0xE9, 0x55, 0xFE, 0xFF, 0xFF] (t_b85 place_decfloat) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x55, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_decfloat.pc code 278) 0xfffffe55 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_decfloat.pc code 278) 0xfffffe55 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 58) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 57) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b86_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 279) (imulR32R32Imm32Effect (π.pc code 279) 6 0 0 0x989680) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 279) (fun s => s.RIP = (π.pc code 279)) (imulR32R32Imm32Effect (π.pc code 279) 6 0 0 0x989680) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b86_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 86)) (place_decfloat.pc code 279)
      [0x69, 0xC0, 0x80, 0x96, 0x98, 0x00] (o_b86_0 place_decfloat)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 280) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 279) (fun s => s.RIP = (place_decfloat.pc code 279)) (imulR32R32Imm32Effect (place_decfloat.pc code 279) 6 0 0 0x989680)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((imulR32R32Imm32Effect_footprint (place_decfloat.pc code 279) 6 0 0 0x989680).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x69, 0xC0, 0x80, 0x96, 0x98, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (imul_r32_r32_imm32_effect_step (place_decfloat.pc code 279) 0xc0 (by kernel_decide) 0x989680) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (imul_r32_r32_imm32_effect_exact (place_decfloat.pc code 279) 0xc0 (by kernel_decide) 0x989680) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)]) (p' := place_decfloat.pc code 280) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b86_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 280) (ForAllInputs (DataStorePre (π.pc code 280) (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s ((π.pc code 280) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 280) 0 (.sib 4 (some 1) 2 (.d8 0x60))) (Reg.operands [.gpr 0, .gpr 4, .gpr 1] [])) #v[55, 4, 1]
    (.nil)

theorem instr_b86_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 280)
      [0x89, 0x44, 0x8C, 0x60] (o_b86_1 place_decfloat)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 281) := by
  have f1 := (spec_89448C60 (place_decfloat.pc code 280)).facts
  have r1 := (spec_89448C60 (place_decfloat.pc code 280)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)]) (p' := place_decfloat.pc code 281) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b86 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .terminate (.br ⟨.local 57, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] 58⟩)

theorem last_b86 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] (place_decfloat.pc code 281)
      [0xE9, 0x46, 0xFE, 0xFF, 0xFF] (t_b86 place_decfloat) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x46, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_decfloat.pc code 281) 0xfffffe46 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_decfloat.pc code 281) 0xfffffe46 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 58) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_decfloat.blockAddr code 57) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b87_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 282) (movR32M32LowEffect (π.pc code 282) 0 (.sib 4 none 0 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 282) (ForAllInputs (DataLoadPre (π.pc code 282) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x60)) s ((π.pc code 282) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 282) 0 (.sib 4 none 0 (.d8 0x60))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b87_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 87)) (place_decfloat.pc code 282)
      [0x8B, 0x44, 0x24, 0x60] (o_b87_0 place_decfloat)
      rmap%[(0, 55), (3, 3), (4, 4), (10, 10), (15, 15)] (place_decfloat.pc code 283) := by
  have f0 := (spec_8B442460 (place_decfloat.pc code 282)).facts
  have r0 := (spec_8B442460 (place_decfloat.pc code 282)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (10, 10), (15, 15)]) (p' := place_decfloat.pc code 283) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b87_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 283) (cmpR32Imm8Effect (π.pc code 283) 3 3 0x9) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 283) (fun s => s.RIP = (π.pc code 283)) (cmpR32Imm8Effect (π.pc code 283) 3 3 0x9) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b87_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (3, 3), (4, 4), (10, 10), (15, 15)] (place_decfloat.pc code 283)
      [0x83, 0xFB, 0x09] (o_b87_1 place_decfloat)
      rmap%[(0, 55), (3, 3), (4, 4), (10, 10), (15, 15), (19, 57)] (place_decfloat.pc code 284) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 283) (fun s => s.RIP = (place_decfloat.pc code 283)) (cmpR32Imm8Effect (place_decfloat.pc code 283) 3 3 0x9)
      [.gpr 3] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place_decfloat.pc code 283) 3 3 0x9).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xFB, 0x09]) f1
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place_decfloat.pc code 283) 0xfb 0x9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place_decfloat.pc code 283) 0xfb 0x9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (10, 10), (15, 15), (19, 57)]) (p' := place_decfloat.pc code 284) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b87 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 92, RegMap.args [(0, 55), (3, 3), (4, 4), (10, 10), (15, 15), (19, 57)] 60⟩ ⟨.local 88, RegMap.args [(0, 55), (3, 3), (4, 4), (10, 10), (15, 15), (19, 57)] 60⟩))

theorem last_b87 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 55), (3, 3), (4, 4), (10, 10), (15, 15), (19, 57)] (place_decfloat.pc code 284)
      [0x74, 0x4D] (t_b87 place_decfloat) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x4D])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 284) 4 0x4d))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 284) 4 0x4d))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 92) (fall := place_decfloat.blockAddr code 88) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b88_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 59 :=
  .letOp (n := 55) (.out (π.pc code 285) (cmpR32Imm8Effect (π.pc code 285) 3 3 0x8) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 56) (.out (π.pc code 285) (cmpR32Imm8Effect (π.pc code 285) 3 3 0x8) (EffectPart.reads (.flag .SF) [.gpr 3] []) (.flag .SF)) #v[3]
    (.letOp (n := 57) (.out (π.pc code 285) (cmpR32Imm8Effect (π.pc code 285) 3 3 0x8) (EffectPart.reads (.flag .OF) [.gpr 3] []) (.flag .OF)) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 285) (fun s => s.RIP = (π.pc code 285)) (cmpR32Imm8Effect (π.pc code 285) 3 3 0x8) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))))

theorem instr_b88_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 88)) (place_decfloat.pc code 285)
      [0x83, 0xFB, 0x08] (o_b88_0 place_decfloat)
      rmap%[(0, 0), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)] (place_decfloat.pc code 286) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 285) (fun s => s.RIP = (place_decfloat.pc code 285)) (cmpR32Imm8Effect (place_decfloat.pc code 285) 3 3 0x8)
      [.gpr 3] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place_decfloat.pc code 285) 3 3 0x8).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xFB, 0x08]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place_decfloat.pc code 285) 0xfb 0x8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place_decfloat.pc code 285) 0xfb 0x8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 57) f0 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)]) (p' := place_decfloat.pc code 286) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b88 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 93, RegMap.args [(0, 0), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩ ⟨.local 89, RegMap.args [(0, 0), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩))

theorem last_b88 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)] (place_decfloat.pc code 286)
      [0x7E, 0x5A] (t_b88 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x7E, 0x5A])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 286) 14 0x5a))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 286) 14 0x5a))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 93) (fall := place_decfloat.blockAddr code 89) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b89_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 287) (leaR32Effect (π.pc code 287) 3 2 (.base 3 (.d8 0xf7))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 287) (fun s => s.RIP = (π.pc code 287)) (leaR32Effect (π.pc code 287) 3 2 (.base 3 (.d8 0xf7))) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b89_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 89)) (place_decfloat.pc code 287)
      [0x8D, 0x53, 0xF7] (o_b89_0 place_decfloat)
      rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (10, 10), (15, 15)] (place_decfloat.pc code 288) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 287) (fun s => s.RIP = (place_decfloat.pc code 287)) (leaR32Effect (place_decfloat.pc code 287) 3 2 (.base 3 (.d8 0xf7)))
      [.gpr 3] [] [.reg 2, .rip] :=
    ((leaR32Effect_footprint (place_decfloat.pc code 287) 3 2 (.base 3 (.d8 0xf7))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8D, 0x53, 0xF7]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_effect_step (place_decfloat.pc code 287) 2 (.base 3 (.d8 0xf7)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_effect_exact (place_decfloat.pc code 287) 2 (.base 3 (.d8 0xf7)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (10, 10), (15, 15)]) (p' := place_decfloat.pc code 288) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b89_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 288) (movR32M32LowEffect (π.pc code 288) 3 (.sib 4 none 0 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 288) (ForAllInputs (DataLoadPre (π.pc code 288) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x58)) s ((π.pc code 288) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 288) 3 (.sib 4 none 0 (.d8 0x58))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b89_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (10, 10), (15, 15)] (place_decfloat.pc code 288)
      [0x8B, 0x5C, 0x24, 0x58] (o_b89_1 place_decfloat)
      rmap%[(0, 0), (2, 55), (3, 57), (4, 4), (10, 10), (15, 15)] (place_decfloat.pc code 289) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 288) (ForAllInputs (DataLoadPre (place_decfloat.pc code 288) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x58)) s ((place_decfloat.pc code 288) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (place_decfloat.pc code 288) 3 (.sib 4 none 0 (.d8 0x58)))
      [.gpr 4] [] [.reg 3, .rip] :=
    ((movR32M32LowEffect_footprint (place_decfloat.pc code 288) 3 (.sib 4 none 0 (.d8 0x58))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x5C, 0x24, 0x58]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place_decfloat.pc code 288) 3 (.sib 4 none 0 (.d8 0x58)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place_decfloat.pc code 288) 3 (.sib 4 none 0 (.d8 0x58)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (2, 55), (3, 57), (4, 4), (10, 10), (15, 15)]) (p' := place_decfloat.pc code 289) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b89_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 289) (leaR32Effect (π.pc code 289) 7 1 (.abs (some 2) 2 0x0)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 289) (fun s => s.RIP = (π.pc code 289)) (leaR32Effect (π.pc code 289) 7 1 (.abs (some 2) 2 0x0)) (Reg.operands [.gpr 2] [])) #v[55]
    (.nil))

theorem instr_b89_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (2, 55), (3, 57), (4, 4), (10, 10), (15, 15)] (place_decfloat.pc code 289)
      [0x8D, 0x0C, 0x95, 0x00, 0x00, 0x00, 0x00] (o_b89_2 place_decfloat)
      rmap%[(0, 0), (1, 59), (2, 55), (3, 57), (4, 4), (10, 10), (15, 15)] (place_decfloat.pc code 290) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 289) (fun s => s.RIP = (place_decfloat.pc code 289)) (leaR32Effect (place_decfloat.pc code 289) 7 1 (.abs (some 2) 2 0x0))
      [.gpr 2] [] [.reg 1, .rip] :=
    ((leaR32Effect_footprint (place_decfloat.pc code 289) 7 1 (.abs (some 2) 2 0x0)).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8D, 0x0C, 0x95, 0x00, 0x00, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_effect_step (place_decfloat.pc code 289) 1 (.abs (some 2) 2 0x0) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_effect_exact (place_decfloat.pc code 289) 1 (.abs (some 2) 2 0x0) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 59), (2, 55), (3, 57), (4, 4), (10, 10), (15, 15)]) (p' := place_decfloat.pc code 290) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b89_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 290) (subR32R32Effect (π.pc code 290) 2 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 1] []) (.reg (.gpr 2))) #v[55, 59]
    (.letOp (n := 62) (.exec (π.pc code 290) (fun s => s.RIP = (π.pc code 290)) (subR32R32Effect (π.pc code 290) 2 2 1) (Reg.operands [.gpr 2, .gpr 1] [])) #v[55, 59]
    (.nil))

theorem instr_b89_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 59), (2, 55), (3, 57), (4, 4), (10, 10), (15, 15)] (place_decfloat.pc code 290)
      [0x29, 0xCA] (o_b89_3 place_decfloat)
      rmap%[(0, 0), (1, 59), (2, 61), (3, 57), (4, 4), (10, 10), (15, 15)] (place_decfloat.pc code 291) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 290) (fun s => s.RIP = (place_decfloat.pc code 290)) (subR32R32Effect (place_decfloat.pc code 290) 2 2 1)
      [.gpr 2, .gpr 1] [] [.reg 2, .flags, .rip] :=
    ((subR32R32Effect_footprint (place_decfloat.pc code 290) 2 2 1).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x29, 0xCA]) f3
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_r32_effect_step (place_decfloat.pc code 290) 0xca (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_r32_effect_exact (place_decfloat.pc code 290) 0xca (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 59), (2, 61), (3, 57), (4, 4), (10, 10), (15, 15)]) (p' := place_decfloat.pc code 291) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b89_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 291) (leaR32Effect (π.pc code 291) 3 1 (.sib 2 (some 3) 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2, .gpr 3] []) (.reg (.gpr 1))) #v[61, 57]
    (.letOp (n := 64) (.exec (π.pc code 291) (fun s => s.RIP = (π.pc code 291)) (leaR32Effect (π.pc code 291) 3 1 (.sib 2 (some 3) 0 .none)) (Reg.operands [.gpr 2, .gpr 3] [])) #v[61, 57]
    (.nil))

theorem instr_b89_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 59), (2, 61), (3, 57), (4, 4), (10, 10), (15, 15)] (place_decfloat.pc code 291)
      [0x8D, 0x0C, 0x1A] (o_b89_4 place_decfloat)
      rmap%[(0, 0), (1, 63), (2, 61), (3, 57), (4, 4), (10, 10), (15, 15)] (place_decfloat.pc code 292) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 291) (fun s => s.RIP = (place_decfloat.pc code 291)) (leaR32Effect (place_decfloat.pc code 291) 3 1 (.sib 2 (some 3) 0 .none))
      [.gpr 2, .gpr 3] [] [.reg 1, .rip] :=
    ((leaR32Effect_footprint (place_decfloat.pc code 291) 3 1 (.sib 2 (some 3) 0 .none)).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8D, 0x0C, 0x1A]) f4
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_effect_step (place_decfloat.pc code 291) 1 (.sib 2 (some 3) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_effect_exact (place_decfloat.pc code 291) 1 (.sib 2 (some 3) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 63), (2, 61), (3, 57), (4, 4), (10, 10), (15, 15)]) (p' := place_decfloat.pc code 292) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b89_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 69 :=
  .letOp (n := 65) (.out (π.pc code 292) (cmpR32Imm8Effect (π.pc code 292) 3 1 0x1e) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[63]
    (.letOp (n := 66) (.out (π.pc code 292) (cmpR32Imm8Effect (π.pc code 292) 3 1 0x1e) (EffectPart.reads (.flag .SF) [.gpr 1] []) (.flag .SF)) #v[63]
    (.letOp (n := 67) (.out (π.pc code 292) (cmpR32Imm8Effect (π.pc code 292) 3 1 0x1e) (EffectPart.reads (.flag .OF) [.gpr 1] []) (.flag .OF)) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 292) (fun s => s.RIP = (π.pc code 292)) (cmpR32Imm8Effect (π.pc code 292) 3 1 0x1e) (Reg.operands [.gpr 1] [])) #v[63]
    (.nil))))

theorem instr_b89_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 63), (2, 61), (3, 57), (4, 4), (10, 10), (15, 15)] (place_decfloat.pc code 292)
      [0x83, 0xF9, 0x1E] (o_b89_5 place_decfloat)
      rmap%[(0, 0), (1, 63), (2, 61), (3, 57), (4, 4), (10, 10), (15, 15), (19, 65), (20, 66), (21, 67)] (place_decfloat.pc code 293) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 292) (fun s => s.RIP = (place_decfloat.pc code 292)) (cmpR32Imm8Effect (place_decfloat.pc code 292) 3 1 0x1e)
      [.gpr 1] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place_decfloat.pc code 292) 3 1 0x1e).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xF9, 0x1E]) f5
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place_decfloat.pc code 292) 0xf9 0x1e (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place_decfloat.pc code 292) 0xf9 0x1e (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 66) f5 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 67) f5 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 63), (2, 61), (3, 57), (4, 4), (10, 10), (15, 15), (19, 65), (20, 66), (21, 67)]) (p' := place_decfloat.pc code 293) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b89 (_π : Placement) : Body LinuxUser.KernelData 69 :=
  .letOp (n := 69) (.pure (condOp 15)) #v[65, 66, 67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 91, RegMap.args [(0, 0), (1, 63), (2, 61), (3, 57), (4, 4), (10, 10), (15, 15), (19, 65), (20, 66), (21, 67)] 70⟩ ⟨.local 90, RegMap.args [(0, 0), (1, 63), (2, 61), (3, 57), (4, 4), (10, 10), (15, 15), (19, 65), (20, 66), (21, 67)] 70⟩))

theorem last_b89 (cm blockCode : CodeMap) :
    InstrLast (n := 69) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 63), (2, 61), (3, 57), (4, 4), (10, 10), (15, 15), (19, 65), (20, 66), (21, 67)] (place_decfloat.pc code 293)
      [0x7F, 0x0C] (t_b89 place_decfloat) := by
  have r6 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x7F, 0x0C])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 293) 15 0xc))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 293) 15 0xc))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 69) r6 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 91) (fall := place_decfloat.blockAddr code 90) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b90_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 294) (movR32R32Effect (π.pc code 294) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 294) (fun s => s.RIP = (π.pc code 294)) (movR32R32Effect (π.pc code 294) 2 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b90_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 90)) (place_decfloat.pc code 294)
      [0x89, 0xC2] (o_b90_0 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 55), (4, 4), (10, 10), (15, 15)] (place_decfloat.pc code 295) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 294) (fun s => s.RIP = (place_decfloat.pc code 294)) (movR32R32Effect (place_decfloat.pc code 294) 2 2 0)
      [.gpr 0] [] [.reg 2, .rip] :=
    ((movR32R32Effect_footprint (place_decfloat.pc code 294) 2 2 0).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xC2]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place_decfloat.pc code 294) 0xc2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place_decfloat.pc code 294) 0xc2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (4, 4), (10, 10), (15, 15)]) (p' := place_decfloat.pc code 295) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b90_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 295) (shrR32ClEffect (π.pc code 295) 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[55, 1]
    (.letOp (n := 58) (.exec (π.pc code 295) (fun s => s.RIP = (π.pc code 295)) (shrR32ClEffect (π.pc code 295) 2 2) (Reg.operands [.gpr 2, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55, 1]
    (.nil))

theorem instr_b90_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (4, 4), (10, 10), (15, 15)] (place_decfloat.pc code 295)
      [0xD3, 0xEA] (o_b90_1 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 57), (4, 4), (10, 10), (15, 15)] (place_decfloat.pc code 296) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 295) (fun s => s.RIP = (place_decfloat.pc code 295)) (shrR32ClEffect (place_decfloat.pc code 295) 2 2)
      [.gpr 2, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 2, .flags, .rip] :=
    ((shrR32ClEffect_footprint (place_decfloat.pc code 295) 2 2).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xD3, 0xEA]) f1
    (fun tsc pf => (StepEffectAt.of_model (shr_r32_cl_effect_step (place_decfloat.pc code 295) 0xea (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shr_r32_cl_effect_exact (place_decfloat.pc code 295) 0xea (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 57), (4, 4), (10, 10), (15, 15)]) (p' := place_decfloat.pc code 296) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b90_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 296) (testR32R32Effect (π.pc code 296) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[57, 57]
    (.letOp (n := 60) (.exec (π.pc code 296) (fun s => s.RIP = (π.pc code 296)) (testR32R32Effect (π.pc code 296) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[57, 57]
    (.nil))

theorem instr_b90_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 57), (4, 4), (10, 10), (15, 15)] (place_decfloat.pc code 296)
      [0x85, 0xD2] (o_b90_2 place_decfloat)
      rmap%[(0, 0), (1, 1), (2, 57), (4, 4), (10, 10), (15, 15), (19, 59)] (place_decfloat.pc code 297) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 296) (fun s => s.RIP = (place_decfloat.pc code 296)) (testR32R32Effect (place_decfloat.pc code 296) 2 2 2)
      [.gpr 2, .gpr 2] [] [.flags, .rip] :=
    ((testR32R32Effect_footprint (place_decfloat.pc code 296) 2 2 2).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x85, 0xD2]) f2
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step (place_decfloat.pc code 296) 0xd2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact (place_decfloat.pc code 296) 0xd2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 57), (4, 4), (10, 10), (15, 15), (19, 59)]) (p' := place_decfloat.pc code 297) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b90 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 60, RegMap.args [(0, 0), (1, 1), (2, 57), (4, 4), (10, 10), (15, 15), (19, 59)] 62⟩ ⟨.local 91, RegMap.args [(0, 0), (1, 1), (2, 57), (4, 4), (10, 10), (15, 15), (19, 59)] 62⟩))

theorem last_b90 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (1, 1), (2, 57), (4, 4), (10, 10), (15, 15), (19, 59)] (place_decfloat.pc code 297)
      [0x0F, 0x85, 0x33, 0xFE, 0xFF, 0xFF] (t_b90 place_decfloat) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x85, 0x33, 0xFE, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place_decfloat.pc code 297) 5 0xfffffe33))
    (fun _ => (jcc_rel32_effect_exact (place_decfloat.pc code 297) 5 0xfffffe33))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 61) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 60) (fall := place_decfloat.blockAddr code 91) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b91_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 298) (ForAllInputs (DataStorePre (π.pc code 298) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 298) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 298) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.nil)

theorem instr_b91_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 91)) (place_decfloat.pc code 298)
      [0x48, 0x89, 0x04, 0x24] (o_b91_0 place_decfloat)
      rmap%[(0, 0), (4, 4)] (place_decfloat.pc code 299) := by
  have f0 := (spec_48890424 (place_decfloat.pc code 298)).facts
  have r0 := (spec_48890424 (place_decfloat.pc code 298)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(0, 0), (4, 4)]) (p' := place_decfloat.pc code 299) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b91 (π : Placement) : Body LinuxUser.KernelData 56 :=
  cutBlock (π.pc code 299)

theorem last_b91 (cm blockCode : CodeMap) :
    InstrLast (n := 56) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (4, 4)] (place_decfloat.pc code 299)
      [0xDB, 0x44, 0x24, 0x54] (t_b91 place_decfloat) :=
  InstrLast.cut

noncomputable def t_b92 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 300)

theorem last_b92 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) (entryMap (live 92)) (place_decfloat.pc code 300)
      [0xDB, 0x44, 0x24, 0x54] (t_b92 place_decfloat) :=
  InstrLast.cut

noncomputable def o_b93_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 301) (ForAllInputs (DataStorePre (π.pc code 301) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 301) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 301) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.nil)

theorem instr_b93_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 93)) (place_decfloat.pc code 301)
      [0x48, 0x89, 0x04, 0x24] (o_b93_0 place_decfloat)
      rmap%[(0, 0), (4, 4)] (place_decfloat.pc code 302) := by
  have f0 := (spec_48890424 (place_decfloat.pc code 301)).facts
  have r0 := (spec_48890424 (place_decfloat.pc code 301)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(0, 0), (4, 4)]) (p' := place_decfloat.pc code 302) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b93 (π : Placement) : Body LinuxUser.KernelData 56 :=
  cutBlock (π.pc code 302)

theorem last_b93 (cm blockCode : CodeMap) :
    InstrLast (n := 56) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 0), (4, 4)] (place_decfloat.pc code 302)
      [0xDB, 0x44, 0x24, 0x54] (t_b93 place_decfloat) :=
  InstrLast.cut

noncomputable def o_b94_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 303) (addR32Imm8Effect (π.pc code 303) 4 9 0x1) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[9]
    (.letOp (n := 56) (.exec (π.pc code 303) (fun s => s.RIP = (π.pc code 303)) (addR32Imm8Effect (π.pc code 303) 4 9 0x1) (Reg.operands [.gpr 9] [])) #v[9]
    (.nil))

theorem instr_b94_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 94)) (place_decfloat.pc code 303)
      [0x41, 0x83, 0xC1, 0x01] (o_b94_0 place_decfloat)
      rmap%[(4, 4), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 304) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 303) (fun s => s.RIP = (place_decfloat.pc code 303)) (addR32Imm8Effect (place_decfloat.pc code 303) 4 9 0x1)
      [.gpr 9] [] [.reg 9, .flags, .rip] :=
    ((addR32Imm8Effect_footprint (place_decfloat.pc code 303) 4 9 0x1).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xC1, 0x01]) f0
    (fun tsc pf => (StepEffectAt.of_model (add_r32_imm8_rex_effect_step (place_decfloat.pc code 303) 0x41 0xc1 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_imm8_rex_effect_exact (place_decfloat.pc code 303) 0x41 0xc1 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15)]) (p' := place_decfloat.pc code 304) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b94 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 304) (addR64Imm8Effect (π.pc code 304) 7 0x4) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 304) (fun s => s.RIP = (π.pc code 304)) (addR64Imm8Effect (π.pc code 304) 7 0x4) (Reg.operands [.gpr 7] [])) #v[7]
    (.terminate (.br ⟨.local 95, RegMap.args [(4, 4), (6, 6), (7, 57), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15)] 59⟩)))

theorem last_b94 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(4, 4), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 304)
      [0x48, 0x83, 0xC7, 0x04] (t_b94 place_decfloat) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 304) (fun s => s.RIP = (place_decfloat.pc code 304)) (addR64Imm8Effect (place_decfloat.pc code 304) 7 0x4)
      [.gpr 7] [] [.reg 7, .flags, .rip] :=
    ((addR64Imm8Effect_footprint (place_decfloat.pc code 304) 7 0x4).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xC7, 0x04]) f1
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step (place_decfloat.pc code 304) 0x48 0xc7 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact (place_decfloat.pc code 304) 0x48 0xc7 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 58) (ρ' := rmap%[(4, 4), (6, 6), (7, 57), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15)]) (p' := (place_decfloat.pc code 305)) f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 59) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b95_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 305) (cmpR32R32Effect (π.pc code 305) 3 9 13) (EffectPart.reads (.flag .ZF) [.gpr 9, .gpr 13] []) (.flag .ZF)) #v[9, 13]
    (.letOp (n := 56) (.exec (π.pc code 305) (fun s => s.RIP = (π.pc code 305)) (cmpR32R32Effect (π.pc code 305) 3 9 13) (Reg.operands [.gpr 9, .gpr 13] [])) #v[9, 13]
    (.nil))

theorem instr_b95_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 95)) (place_decfloat.pc code 305)
      [0x45, 0x39, 0xE9] (o_b95_0 place_decfloat)
      rmap%[(4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55)] (place_decfloat.pc code 306) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 305) (fun s => s.RIP = (place_decfloat.pc code 305)) (cmpR32R32Effect (place_decfloat.pc code 305) 3 9 13)
      [.gpr 9, .gpr 13] [] [.flags, .rip] :=
    ((cmpR32R32Effect_footprint (place_decfloat.pc code 305) 3 9 13).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x39, 0xE9]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_rex_effect_step (place_decfloat.pc code 305) 0x45 0xe9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_rex_effect_exact (place_decfloat.pc code 305) 0x45 0xe9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55)]) (p' := place_decfloat.pc code 306) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b95 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 99, RegMap.args [(4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩ ⟨.local 96, RegMap.args [(4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩))

theorem last_b95 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55)] (place_decfloat.pc code 306)
      [0x74, 0x3B] (t_b95 place_decfloat) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x3B])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 306) 4 0x3b))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 306) 4 0x3b))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 99) (fall := place_decfloat.blockAddr code 96) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b96_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 307) (movR32M32LowEffect (π.pc code 307) 0 (.base 7 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 307) (ForAllInputs (DataLoadPre (π.pc code 307) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 307) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 307) 0 (.base 7 .none)) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b96_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 96)) (place_decfloat.pc code 307)
      [0x8B, 0x07] (o_b96_0 place_decfloat)
      rmap%[(0, 55), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 308) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 307) (ForAllInputs (DataLoadPre (place_decfloat.pc code 307) (fun s => AddrMode.addr (.base 7 .none) s ((place_decfloat.pc code 307) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (place_decfloat.pc code 307) 0 (.base 7 .none))
      [.gpr 7] [] [.reg 0, .rip] :=
    ((movR32M32LowEffect_footprint (place_decfloat.pc code 307) 0 (.base 7 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x07]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place_decfloat.pc code 307) 0 (.base 7 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place_decfloat.pc code 307) 0 (.base 7 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15)]) (p' := place_decfloat.pc code 308) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b96_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 308) (xorR32R32Effect (π.pc code 308) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 308) (fun s => s.RIP = (π.pc code 308)) (xorR32R32Effect (π.pc code 308) 2 2 2) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b96_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 308)
      [0x31, 0xD2] (o_b96_1 place_decfloat)
      rmap%[(0, 55), (2, 57), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 309) := by
  have f1 := (spec_31D2 (place_decfloat.pc code 308)).facts
  have r1 := (spec_31D2 (place_decfloat.pc code 308)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (2, 57), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15)]) (p' := place_decfloat.pc code 309) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b96_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 62 :=
  .letOp (n := 59) (.out (π.pc code 309) (divR32Effect (π.pc code 309) 3 11) (EffectPart.reads (.reg (.gpr 2)) [.gpr 11, .gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[11, 57, 55]
    (.letOp (n := 60) (.out (π.pc code 309) (divR32Effect (π.pc code 309) 3 11) (EffectPart.reads (.reg (.gpr 0)) [.gpr 11, .gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[11, 57, 55]
    (.letOp (n := 61) (.exec (π.pc code 309) (DivPre (fun s => s.RIP = (π.pc code 309)) (fun s => DivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 11 : Operand 32).read s))) (divR32Effect (π.pc code 309) 3 11) (Reg.operands [.gpr 11, .gpr 2, .gpr 0] [])) #v[11, 57, 55]
    (.nil)))

theorem instr_b96_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (2, 57), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 309)
      [0x41, 0xF7, 0xF3] (o_b96_2 place_decfloat)
      rmap%[(0, 60), (2, 59), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 310) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 309) (DivPre (fun s => s.RIP = (place_decfloat.pc code 309)) (fun s => DivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 11 : Operand 32).read s))) (divR32Effect (place_decfloat.pc code 309) 3 11)
      [.gpr 11, .gpr 2, .gpr 0] [] [.reg 2, .reg 0, .flags, .rip] :=
    ((divR32Effect_footprint (place_decfloat.pc code 309) 3 11).facts (DivPre.of_stateOf pre_rip (by lift_reads)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xF7, 0xF3]) f2
    (fun tsc pf => (StepEffectAt.of_model (div_r32_rex_effect_step (place_decfloat.pc code 309) 0x41 0xf3 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (div_r32_rex_effect_exact (place_decfloat.pc code 309) 0x41 0xf3 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 60) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 60), (2, 59), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15)]) (p' := place_decfloat.pc code 310) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b96_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 64 :=
  .letOp (n := 62) (.out (π.pc code 310) (leaR32Effect (π.pc code 310) 4 1 (.sib 0 (some 8) 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0, .gpr 8] []) (.reg (.gpr 1))) #v[60, 8]
    (.letOp (n := 63) (.exec (π.pc code 310) (fun s => s.RIP = (π.pc code 310)) (leaR32Effect (π.pc code 310) 4 1 (.sib 0 (some 8) 0 .none)) (Reg.operands [.gpr 0, .gpr 8] [])) #v[60, 8]
    (.nil))

theorem instr_b96_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 60), (2, 59), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 310)
      [0x42, 0x8D, 0x0C, 0x00] (o_b96_3 place_decfloat)
      rmap%[(0, 60), (1, 62), (2, 59), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 311) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 310) (fun s => s.RIP = (place_decfloat.pc code 310)) (leaR32Effect (place_decfloat.pc code 310) 4 1 (.sib 0 (some 8) 0 .none))
      [.gpr 0, .gpr 8] [] [.reg 1, .rip] :=
    ((leaR32Effect_footprint (place_decfloat.pc code 310) 4 1 (.sib 0 (some 8) 0 .none)).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x42, 0x8D, 0x0C, 0x00]) f3
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place_decfloat.pc code 310) 0x42 (by kernel_decide) 1 (.sib 0 (some 8) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place_decfloat.pc code 310) 0x42 (by kernel_decide) 1 (.sib 0 (some 8) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 62) (InstrInsideOn.out (n := 62) f3 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 60), (1, 62), (2, 59), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15)]) (p' := place_decfloat.pc code 311) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b96_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 66 :=
  .letOp (n := 64) (.out (π.pc code 311) (movR32R32Effect (π.pc code 311) 3 14 2) (EffectPart.reads (.reg (.gpr 14)) [.gpr 2] []) (.reg (.gpr 14))) #v[59]
    (.letOp (n := 65) (.exec (π.pc code 311) (fun s => s.RIP = (π.pc code 311)) (movR32R32Effect (π.pc code 311) 3 14 2) (Reg.operands [.gpr 2] [])) #v[59]
    (.nil))

theorem instr_b96_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 60), (1, 62), (2, 59), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15)] (place_decfloat.pc code 311)
      [0x41, 0x89, 0xD6] (o_b96_4 place_decfloat)
      rmap%[(0, 60), (1, 62), (2, 59), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15)] (place_decfloat.pc code 312) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 311) (fun s => s.RIP = (place_decfloat.pc code 311)) (movR32R32Effect (place_decfloat.pc code 311) 3 14 2)
      [.gpr 2] [] [.reg 14, .rip] :=
    ((movR32R32Effect_footprint (place_decfloat.pc code 311) 3 14 2).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x89, 0xD6]) f4
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place_decfloat.pc code 311) 0x41 0xd6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place_decfloat.pc code 311) 0x41 0xd6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 64) (InstrInsideOn.out (n := 64) f4 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 60), (1, 62), (2, 59), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15)]) (p' := place_decfloat.pc code 312) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b96_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 68 :=
  .letOp (n := 66) (.out (π.pc code 312) (movR32Imm32Effect (π.pc code 312) 5 0 0x3b9aca00) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 67) (.exec (π.pc code 312) (fun s => s.RIP = (π.pc code 312)) (movR32Imm32Effect (π.pc code 312) 5 0 0x3b9aca00) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b96_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 60), (1, 62), (2, 59), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15)] (place_decfloat.pc code 312)
      [0xB8, 0x00, 0xCA, 0x9A, 0x3B] (o_b96_5 place_decfloat)
      rmap%[(0, 66), (1, 62), (2, 59), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15)] (place_decfloat.pc code 313) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 312) (fun s => s.RIP = (place_decfloat.pc code 312)) (movR32Imm32Effect (place_decfloat.pc code 312) 5 0 0x3b9aca00)
      [] [] [.reg 0, .rip] :=
    ((movR32Imm32Effect_footprint (place_decfloat.pc code 312) 5 0 0x3b9aca00).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xB8, 0x00, 0xCA, 0x9A, 0x3B]) f5
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place_decfloat.pc code 312) 0xb8 (by kernel_decide) 0x3b9aca00) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place_decfloat.pc code 312) 0xb8 (by kernel_decide) 0x3b9aca00) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 66) (InstrInsideOn.out (n := 66) f5 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 67) (ρ' := rmap%[(0, 66), (1, 62), (2, 59), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15)]) (p' := place_decfloat.pc code 313) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b96_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 68 70 :=
  .letOp (n := 68) (.out (π.pc code 313) (xorR32R32Effect (π.pc code 313) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 69) (.exec (π.pc code 313) (fun s => s.RIP = (π.pc code 313)) (xorR32R32Effect (π.pc code 313) 2 2 2) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b96_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 68) engineMachine cm blockCode rmap%[(0, 66), (1, 62), (2, 59), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15)] (place_decfloat.pc code 313)
      [0x31, 0xD2] (o_b96_6 place_decfloat)
      rmap%[(0, 66), (1, 62), (2, 68), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15)] (place_decfloat.pc code 314) := by
  have f6 := (spec_31D2 (place_decfloat.pc code 313)).facts
  have r6 := (spec_31D2 (place_decfloat.pc code 313)).run cm blockCode
  refine InstrStepOn.ofInside (n := 68) (InstrInsideOn.out (n := 68) f6 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 66), (1, 62), (2, 68), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15)]) (p' := place_decfloat.pc code 314) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b96_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 70 72 :=
  .letOp (n := 70) (.out (π.pc code 314) (idivR32Effect (π.pc code 314) 3 11) (EffectPart.reads (.reg (.gpr 0)) [.gpr 11, .gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[11, 68, 66]
    (.letOp (n := 71) (.exec (π.pc code 314) (DivPre (fun s => s.RIP = (π.pc code 314)) (fun s => IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 11 : Operand 32).read s))) (idivR32Effect (π.pc code 314) 3 11) (Reg.operands [.gpr 11, .gpr 2, .gpr 0] [])) #v[11, 68, 66]
    (.nil))

theorem instr_b96_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 70) engineMachine cm blockCode rmap%[(0, 66), (1, 62), (2, 68), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15)] (place_decfloat.pc code 314)
      [0x41, 0xF7, 0xFB] (o_b96_7 place_decfloat)
      rmap%[(0, 70), (1, 62), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15)] (place_decfloat.pc code 315) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 314) (DivPre (fun s => s.RIP = (place_decfloat.pc code 314)) (fun s => IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 11 : Operand 32).read s))) (idivR32Effect (place_decfloat.pc code 314) 3 11)
      [.gpr 11, .gpr 2, .gpr 0] [] [.reg 2, .reg 0, .flags, .rip] :=
    ((idivR32Effect_footprint (place_decfloat.pc code 314) 3 11).facts (DivPre.of_stateOf pre_rip (by lift_reads)))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xF7, 0xFB]) f7
    (fun tsc pf => (StepEffectAt.of_model (idiv_r32_rex_effect_step (place_decfloat.pc code 314) 0x41 0xfb (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (idiv_r32_rex_effect_exact (place_decfloat.pc code 314) 0x41 0xfb (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 70) (InstrInsideOn.out (n := 70) f7 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 70), (1, 62), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15)]) (p' := place_decfloat.pc code 315) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b96_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 72 73 :=
  .letOp (n := 72) (.exec (π.pc code 315) (ForAllInputs (DataStorePre (π.pc code 315) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 315) + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect (π.pc code 315) 1 (.base 7 .none)) (Reg.operands [.gpr 1, .gpr 7] [])) #v[62, 7]
    (.nil)

theorem instr_b96_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 72) engineMachine cm blockCode rmap%[(0, 70), (1, 62), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15)] (place_decfloat.pc code 315)
      [0x89, 0x0F] (o_b96_8 place_decfloat)
      rmap%[(0, 70), (1, 62), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15)] (place_decfloat.pc code 316) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 315) (ForAllInputs (DataStorePre (place_decfloat.pc code 315) (fun s => AddrMode.addr (.base 7 .none) s ((place_decfloat.pc code 315) + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect (place_decfloat.pc code 315) 1 (.base 7 .none))
      [.gpr 1, .gpr 7] [] [.rip] :=
    ((movM32R32LowEffect_footprint (place_decfloat.pc code 315) 1 (.base 7 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x0F]) f8
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data (place_decfloat.pc code 315) 1 (.base 7 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data (place_decfloat.pc code 315) 1 (.base 7 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 72) (InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 70), (1, 62), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15)]) (p' := place_decfloat.pc code 316) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b96_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 75 :=
  .letOp (n := 73) (.out (π.pc code 316) (imulR32R32Effect (π.pc code 316) 4 0 14) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 14] []) (.reg (.gpr 0))) #v[70, 64]
    (.letOp (n := 74) (.exec (π.pc code 316) (fun s => s.RIP = (π.pc code 316)) (imulR32R32Effect (π.pc code 316) 4 0 14) (Reg.operands [.gpr 0, .gpr 14] [])) #v[70, 64]
    (.nil))

theorem instr_b96_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 70), (1, 62), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15)] (place_decfloat.pc code 316)
      [0x41, 0x0F, 0xAF, 0xC6] (o_b96_9 place_decfloat)
      rmap%[(0, 73), (1, 62), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15)] (place_decfloat.pc code 317) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 316) (fun s => s.RIP = (place_decfloat.pc code 316)) (imulR32R32Effect (place_decfloat.pc code 316) 4 0 14)
      [.gpr 0, .gpr 14] [] [.reg 0, .flags, .rip] :=
    ((imulR32R32Effect_footprint (place_decfloat.pc code 316) 4 0 14).facts pre_rip)
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x0F, 0xAF, 0xC6]) f9
    (fun tsc pf => (StepEffectAt.of_model (imul_r32_r32_rex_effect_step (place_decfloat.pc code 316) 0x41 (by kernel_decide) 0xc6 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (imul_r32_r32_rex_effect_exact (place_decfloat.pc code 316) 0x41 (by kernel_decide) 0xc6 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f9 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 73), (1, 62), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15)]) (p' := place_decfloat.pc code 317) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b96_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 75 77 :=
  .letOp (n := 75) (.out (π.pc code 317) (movR32R32Effect (π.pc code 317) 3 8 0) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[73]
    (.letOp (n := 76) (.exec (π.pc code 317) (fun s => s.RIP = (π.pc code 317)) (movR32R32Effect (π.pc code 317) 3 8 0) (Reg.operands [.gpr 0] [])) #v[73]
    (.nil))

theorem instr_b96_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 75) engineMachine cm blockCode rmap%[(0, 73), (1, 62), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15)] (place_decfloat.pc code 317)
      [0x41, 0x89, 0xC0] (o_b96_10 place_decfloat)
      rmap%[(0, 73), (1, 62), (4, 4), (6, 6), (7, 7), (8, 75), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15)] (place_decfloat.pc code 318) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 317) (fun s => s.RIP = (place_decfloat.pc code 317)) (movR32R32Effect (place_decfloat.pc code 317) 3 8 0)
      [.gpr 0] [] [.reg 8, .rip] :=
    ((movR32R32Effect_footprint (place_decfloat.pc code 317) 3 8 0).facts pre_rip)
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x89, 0xC0]) f10
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place_decfloat.pc code 317) 0x41 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place_decfloat.pc code 317) 0x41 0xc0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 75) (InstrInsideOn.out (n := 75) f10 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 76) (ρ' := rmap%[(0, 73), (1, 62), (4, 4), (6, 6), (7, 7), (8, 75), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15)]) (p' := place_decfloat.pc code 318) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b96_11 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 77 79 :=
  .letOp (n := 77) (.out (π.pc code 318) (cmpR32R32Effect (π.pc code 318) 3 9 15) (EffectPart.reads (.flag .ZF) [.gpr 9, .gpr 15] []) (.flag .ZF)) #v[9, 15]
    (.letOp (n := 78) (.exec (π.pc code 318) (fun s => s.RIP = (π.pc code 318)) (cmpR32R32Effect (π.pc code 318) 3 9 15) (Reg.operands [.gpr 9, .gpr 15] [])) #v[9, 15]
    (.nil))

theorem instr_b96_11 (cm blockCode : CodeMap) :
    InstrStepOn (n := 77) engineMachine cm blockCode rmap%[(0, 73), (1, 62), (4, 4), (6, 6), (7, 7), (8, 75), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15)] (place_decfloat.pc code 318)
      [0x45, 0x39, 0xF9] (o_b96_11 place_decfloat)
      rmap%[(0, 73), (1, 62), (4, 4), (6, 6), (7, 7), (8, 75), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15), (19, 77)] (place_decfloat.pc code 319) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place_decfloat.pc code 318) (fun s => s.RIP = (place_decfloat.pc code 318)) (cmpR32R32Effect (place_decfloat.pc code 318) 3 9 15)
      [.gpr 9, .gpr 15] [] [.flags, .rip] :=
    ((cmpR32R32Effect_footprint (place_decfloat.pc code 318) 3 9 15).facts pre_rip)
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x39, 0xF9]) f11
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_rex_effect_step (place_decfloat.pc code 318) 0x45 0xf9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_rex_effect_exact (place_decfloat.pc code 318) 0x45 0xf9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 77) (InstrInsideOn.out (n := 77) f11 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 78) (ρ' := rmap%[(0, 73), (1, 62), (4, 4), (6, 6), (7, 7), (8, 75), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15), (19, 77)]) (p' := place_decfloat.pc code 319) f11 r11 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b96 (_π : Placement) : Body LinuxUser.KernelData 79 :=
  .letOp (n := 79) (.pure (condOp 5)) #v[77]
    (.terminate (.condBr (Fin.last 79) ⟨.local 94, RegMap.args [(0, 73), (1, 62), (4, 4), (6, 6), (7, 7), (8, 75), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15), (19, 77)] 80⟩ ⟨.local 97, RegMap.args [(0, 73), (1, 62), (4, 4), (6, 6), (7, 7), (8, 75), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15), (19, 77)] 80⟩))

theorem last_b96 (cm blockCode : CodeMap) :
    InstrLast (n := 79) engineMachine cm blockCode (ReachedV engineMachine cm code place_decfloat ctx (ir place_decfloat)) rmap%[(0, 73), (1, 62), (4, 4), (6, 6), (7, 7), (8, 75), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15), (19, 77)] (place_decfloat.pc code 319)
      [0x75, 0xCD] (t_b96 place_decfloat) := by
  have r12 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0xCD])
    (fun _ => (jcc_rel8_effect_step (place_decfloat.pc code 319) 5 0xcd))
    (fun _ => (jcc_rel8_effect_exact (place_decfloat.pc code 319) 5 0xcd))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 79) r12 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_decfloat.blockAddr code 94) (fall := place_decfloat.blockAddr code 97) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.decfloat
