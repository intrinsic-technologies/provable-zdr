/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.forward
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Addps
import X86Proofs.Lift.Generated.Footprints.Addss
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cvtsi2ss
import X86Proofs.Lift.Generated.Footprints.Cwd
import X86Proofs.Lift.Generated.Footprints.Divps
import X86Proofs.Lift.Generated.Footprints.Divss
import X86Proofs.Lift.Generated.Footprints.Idiv
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Maxss
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movaps
import X86Proofs.Lift.Generated.Footprints.Movhps
import X86Proofs.Lift.Generated.Footprints.Movlps
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movups
import X86Proofs.Lift.Generated.Footprints.Mulps
import X86Proofs.Lift.Generated.Footprints.Mulss
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Shufps
import X86Proofs.Lift.Generated.Footprints.Sqrtss
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Subss
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Ucomiss
import X86Proofs.Lift.Generated.Footprints.Unpckhps
import X86Proofs.Lift.Generated.Footprints.Unpcklps
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Generated.Footprints.Xorps
import X86Proofs.Lift.Sections
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.forward

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_F30F5ED0 (p : BitVec 64) :
    EngineSpec p [0xF3, 0x0F, 0x5E, 0xD0] (FpMasked (fun s => s.RIP = p)) (divssXmmXmmEffect p 4 2 0)
      [.xmm 2, .xmm 0, .mxcsr] [] [.mxcsr, .xmm 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x5E, 0xD0]) ?f
    (fun tsc pf => (StepEffectAt.of_fp fpSsePre (divss_xmm_xmm_effect_step p 0xd0 (by kernel_decide)) divssXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSsePre (divss_xmm_xmm_effect_exact p 0xd0 (by kernel_decide)) divssXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((divssXmmXmmEffect_footprint p 4 2 0).facts (FpMasked.of_stateOf (by decide) pre_rip))

private theorem spec_4805B0000000 (p : BitVec 64) :
    EngineSpec p [0x48, 0x05, 0xB0, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (addRaxImm32Effect p 0xb0)
      [.gpr 0] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x05, 0xB0, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_rax_imm32_effect_step p 0x48 0xb0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_rax_imm32_effect_exact p 0x48 0xb0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addRaxImm32Effect_footprint p 0xb0).facts pre_rip)

private theorem spec_4889442470 (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0x44, 0x24, 0x70] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s (p + BitVec.ofNat 64 5)) 8)) (movM64R64Effect p 0 (.sib 4 none 0 (.d8 0x70)))
      [.gpr 0, .gpr 4] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x44, 0x24, 0x70]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data p 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x70)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data p 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x70)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM64R64Effect_footprint p 0 (.sib 4 none 0 (.d8 0x70))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

noncomputable def o_b231_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 1360) (movssXmmM32Effect (π.pc code 1360) 8 2 (.rip (π.rel32 code 46))) (EffectPart.reads (.reg (.xmm 2)) [] []) (.reg (.xmm 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 1360) (ForAllInputs (DataLoadPre (π.pc code 1360) (fun s => AddrMode.addr (.rip (π.rel32 code 46)) s ((π.pc code 1360) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 1360) 8 2 (.rip (π.rel32 code 46))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b231_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 57), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1360)
      [0xF3, 0x0F, 0x10, 0x15, 0xF1, 0xF5, 0x00, 0x00] (o_b231_2 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 57), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1361) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1360) (ForAllInputs (DataLoadPre (place_forward.pc code 1360) (fun s => AddrMode.addr (.rip (place_forward.rel32 code 46)) s ((place_forward.pc code 1360) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (place_forward.pc code 1360) 8 2 (.rip (place_forward.rel32 code 46)))
      [] [] [.xmm 2, .rip] :=
    ((movssXmmM32Effect_footprint (place_forward.pc code 1360) 8 2 (.rip (place_forward.rel32 code 46))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x10, 0x15, 0xF1, 0xF5, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_sseLoad (fun _ => (movss_xmm_m32_effect_step_data (place_forward.pc code 1360) 2 (.rip (place_forward.rel32 code 46)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseLoad (fun _ => (movss_xmm_m32_effect_exact_data (place_forward.pc code 1360) 2 (.rip (place_forward.rel32 code 46)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 57), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1361) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b231_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 1361) (movR32M32Effect (π.pc code 1361) 11 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 11)) [.gpr 4] []) (.reg (.gpr 11))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 1361) (ForAllInputs (DataLoadPre (π.pc code 1361) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 1361) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 1361) 11 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b231_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 57), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1361)
      [0x44, 0x8B, 0x5C, 0x24, 0x18] (o_b231_3 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 57), (10, 55), (11, 61), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1362) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1361) (ForAllInputs (DataLoadPre (place_forward.pc code 1361) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((place_forward.pc code 1361) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (place_forward.pc code 1361) 11 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 4] [] [.reg 11, .rip] :=
    ((movR32M32Effect_footprint (place_forward.pc code 1361) 11 (.sib 4 none 0 (.d8 0x18))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x5C, 0x24, 0x18]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data (place_forward.pc code 1361) 0x44 (by kernel_decide) 3 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data (place_forward.pc code 1361) 0x44 (by kernel_decide) 3 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 11)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 57), (10, 55), (11, 61), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1362) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b231_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 1362) (movR32M32Effect (π.pc code 1362) 9 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 1362) (ForAllInputs (DataLoadPre (π.pc code 1362) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 1362) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 1362) 9 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b231_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 57), (10, 55), (11, 61), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1362)
      [0x44, 0x8B, 0x4C, 0x24, 0x20] (o_b231_4 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 57), (9, 63), (10, 55), (11, 61), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1363) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1362) (ForAllInputs (DataLoadPre (place_forward.pc code 1362) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((place_forward.pc code 1362) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (place_forward.pc code 1362) 9 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 4] [] [.reg 9, .rip] :=
    ((movR32M32Effect_footprint (place_forward.pc code 1362) 9 (.sib 4 none 0 (.d8 0x20))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x4C, 0x24, 0x20]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data (place_forward.pc code 1362) 0x44 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data (place_forward.pc code 1362) 0x44 (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 57), (9, 63), (10, 55), (11, 61), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1363) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b231_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 1363) (movssXmmM32Effect (π.pc code 1363) 6 3 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.xmm 3)) [.gpr 4] []) (.reg (.xmm 3))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 1363) (ForAllInputs (DataLoadPre (π.pc code 1363) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 1363) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 1363) 6 3 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b231_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 57), (9, 63), (10, 55), (11, 61), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1363)
      [0xF3, 0x0F, 0x10, 0x5C, 0x24, 0x40] (o_b231_5 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 57), (9, 63), (10, 55), (11, 61), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 59), (26, 65), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1364) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_forward.pc code 1363) (ForAllInputs (DataLoadPre (place_forward.pc code 1363) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((place_forward.pc code 1363) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (place_forward.pc code 1363) 6 3 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 4] [] [.xmm 3, .rip] :=
    ((movssXmmM32Effect_footprint (place_forward.pc code 1363) 6 3 (.sib 4 none 0 (.d8 0x40))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x10, 0x5C, 0x24, 0x40]) f5
    (fun tsc pf => (StepEffectAt.of_sseLoad (fun _ => (movss_xmm_m32_effect_step_data (place_forward.pc code 1363) 3 (.sib 4 none 0 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseLoad (fun _ => (movss_xmm_m32_effect_exact_data (place_forward.pc code 1363) 3 (.sib 4 none 0 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.xmm 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 57), (9, 63), (10, 55), (11, 61), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 59), (26, 65), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1364) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b231_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 70 :=
  .letOp (n := 67) (.out (π.pc code 1364) (divssXmmXmmEffect (π.pc code 1364) 4 2 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[59, 23, 39]
    (.letOp (n := 68) (.out (π.pc code 1364) (divssXmmXmmEffect (π.pc code 1364) 4 2 0) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.xmm 2))) #v[59, 23, 39]
    (.letOp (n := 69) (.exec (π.pc code 1364) (FpMasked (fun s => s.RIP = (π.pc code 1364))) (divssXmmXmmEffect (π.pc code 1364) 4 2 0) (Reg.operands [.xmm 2, .xmm 0, .mxcsr] [])) #v[59, 23, 39]
    (.nil)))

theorem instr_b231_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 57), (9, 63), (10, 55), (11, 61), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 59), (26, 65), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1364)
      [0xF3, 0x0F, 0x5E, 0xD0] (o_b231_6 place_forward)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 57), (9, 63), (10, 55), (11, 61), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 68), (26, 65), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 67), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1365) := by
  have f6 := (spec_F30F5ED0 (place_forward.pc code 1364)).facts
  have r6 := (spec_F30F5ED0 (place_forward.pc code 1364)).run cm blockCode
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 68) f6 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 69) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 57), (9, 63), (10, 55), (11, 61), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 68), (26, 65), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 67), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1365) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b231 (_π : Placement) : Body LinuxUser.KernelData 70 :=
  .terminate (.br ⟨.local 15, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 57), (9, 63), (10, 55), (11, 61), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 68), (26, 65), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 67), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩)

theorem last_b231 (cm blockCode : CodeMap) :
    InstrLast (n := 70) engineMachine cm blockCode (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (8, 57), (9, 63), (10, 55), (11, 61), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 68), (26, 65), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 67), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1365)
      [0xE9, 0x6B, 0xEB, 0xFF, 0xFF] (t_b231 place_forward) := by
  have r7 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x6B, 0xEB, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_forward.pc code 1365) 0xffffeb6b (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_forward.pc code 1365) 0xffffeb6b (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 70) r7 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_forward.blockAddr code 15) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b232_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 1366) (addRaxImm32Effect (π.pc code 1366) 0xb0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 1366) (fun s => s.RIP = (π.pc code 1366)) (addRaxImm32Effect (π.pc code 1366) 0xb0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b232_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 232)) (place_forward.pc code 1366)
      [0x48, 0x05, 0xB0, 0x00, 0x00, 0x00] (o_b232_0 place_forward)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1367) := by
  have f0 := (spec_4805B0000000 (place_forward.pc code 1366)).facts
  have r0 := (spec_4805B0000000 (place_forward.pc code 1366)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1367) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b232_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 1367) (ForAllInputs (DataStorePre (π.pc code 1367) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s ((π.pc code 1367) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 1367) 0 (.sib 4 none 0 (.d8 0x70))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.nil)

theorem instr_b232_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1367)
      [0x48, 0x89, 0x44, 0x24, 0x70] (o_b232_1 place_forward)
      rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1368) := by
  have f1 := (spec_4889442470 (place_forward.pc code 1367)).facts
  have r1 := (spec_4889442470 (place_forward.pc code 1367)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_forward.pc code 1368) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b232 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .terminate (.br ⟨.local 206, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩)

theorem last_b232 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place_forward ctx (ir place_forward)) rmap%[(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_forward.pc code 1368)
      [0xE9, 0xAB, 0xFD, 0xFF, 0xFF] (t_b232 place_forward) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xAB, 0xFD, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_forward.pc code 1368) 0xfffffdab (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_forward.pc code 1368) 0xfffffdab (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 58) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_forward.blockAddr code 206) (by kernel_rfl) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.forward
