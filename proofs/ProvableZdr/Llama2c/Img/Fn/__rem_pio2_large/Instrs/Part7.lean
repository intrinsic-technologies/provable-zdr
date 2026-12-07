/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Addsd
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Comisd
import X86Proofs.Lift.Generated.Footprints.Cvtsi2sd
import X86Proofs.Lift.Generated.Footprints.Cvttpd2dq
import X86Proofs.Lift.Generated.Footprints.Cvttsd2si
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movapd
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movsd
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movups
import X86Proofs.Lift.Generated.Footprints.Mulsd
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Sar
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Subsd
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Ucomisd
import X86Proofs.Lift.Generated.Footprints.Unpcklpd
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Generated.Footprints.Xorpd
import X86Proofs.Lift.Sections
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_4883E808 (p : BitVec 64) :
    EngineSpec p [0x48, 0x83, 0xE8, 0x08] (fun s => s.RIP = p) (subR64Imm8Effect p 0 0x8)
      [.gpr 0] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xE8, 0x08]) ?f
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step p 0x48 0xe8 0x8 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact p 0x48 0xe8 0x8 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subR64Imm8Effect_footprint p 0 0x8).facts pre_rip)

private theorem spec_660FEFC0 (p : BitVec 64) :
    EngineSpec p [0x66, 0x0F, 0xEF, 0xC0] (fun s => s.RIP = p) (pxorXmmXmmEffect p 4 0 0)
      [.xmm 0, .xmm 0] [] [.xmm 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xEF, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_sse2 (pxor_xmm_xmm_effect_step p 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pxor_xmm_xmm_effect_exact p 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((pxorXmmXmmEffect_footprint p 4 0 0).facts pre_rip)

private theorem spec_83FF01 (p : BitVec 64) :
    EngineSpec p [0x83, 0xFF, 0x01] (fun s => s.RIP = p) (cmpR32Imm8Effect p 3 7 0x1)
      [.gpr 7] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xFF, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step p 0xff 0x1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact p 0xff 0x1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR32Imm8Effect_footprint p 3 7 0x1).facts pre_rip)

private theorem spec_F2410F5804F8 (p : BitVec 64) :
    EngineSpec p [0xF2, 0x41, 0x0F, 0x58, 0x04, 0xF8] (FpMasked (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 8 (some 7) 3 .none) s (p + BitVec.ofNat 64 6)) 8))) (addsdXmmM64Effect p 6 0 (.sib 8 (some 7) 3 .none))
      [.xmm 0, .mxcsr, .gpr 8, .gpr 7] [] [.mxcsr, .xmm 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x41, 0x0F, 0x58, 0x04, 0xF8]) ?f
    (fun tsc pf => (StepEffectAt.of_fp fpSse2LoadPre (addsd_xmm_m64_rex_effect_step_data p 0x41 (by kernel_decide) 0 (.sib 8 (some 7) 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) addsdXmmM64Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2LoadPre (addsd_xmm_m64_rex_effect_exact_data p 0x41 (by kernel_decide) 0 (.sib 8 (some 7) 3 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) addsdXmmM64Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addsdXmmM64Effect_footprint p 6 0 (.sib 8 (some 7) 3 .none)).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))

private theorem spec_4883EF01 (p : BitVec 64) :
    EngineSpec p [0x48, 0x83, 0xEF, 0x01] (fun s => s.RIP = p) (subR64Imm8Effect p 7 0x1)
      [.gpr 7] [] [.reg 7, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xEF, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step p 0x48 0xef 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact p 0x48 0xef 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subR64Imm8Effect_footprint p 7 0x1).facts pre_rip)

private theorem spec_85C9 (p : BitVec 64) :
    EngineSpec p [0x85, 0xC9] (fun s => s.RIP = p) (testR32R32Effect p 2 1 1)
      [.gpr 1, .gpr 1] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x85, 0xC9]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step p 0xc9 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact p 0xc9 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 2 1 1).facts pre_rip)

private theorem spec_488B442438 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0x44, 0x24, 0x38] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s (p + BitVec.ofNat 64 5)) 8)) (movR64M64Effect p 0 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 4] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x44, 0x24, 0x38]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x38)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x38)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 0 (.sib 4 none 0 (.d8 0x38))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_0F1108 (p : BitVec 64) :
    EngineSpec p [0x0F, 0x11, 0x08] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 0 .none) s (p + BitVec.ofNat 64 3)) 16)) (movupsM128XmmEffect p 3 1 (.base 0 .none))
      [.xmm 1, .gpr 0] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x08]) ?f
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data p 1 (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data p 1 (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movupsM128XmmEffect_footprint p 3 1 (.base 0 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_F20F114010 (p : BitVec 64) :
    EngineSpec p [0xF2, 0x0F, 0x11, 0x40, 0x10] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s (p + BitVec.ofNat 64 5)) 8)) (movsdM64XmmEffect p 5 0 (.base 0 (.d8 0x10)))
      [.xmm 0, .gpr 0] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x11, 0x40, 0x10]) ?f
    (fun tsc pf => (StepEffectAt.of_sse2Store (fun _ => (movsd_m64_xmm_effect_step_data p 0 (.base 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Store (fun _ => (movsd_m64_xmm_effect_exact_data p 0 (.base 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movsdM64XmmEffect_footprint p 5 0 (.base 0 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

noncomputable def o_b114_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 480) (subR64Imm8Effect (π.pc code 480) 0 0x8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 480) (fun s => s.RIP = (π.pc code 480)) (subR64Imm8Effect (π.pc code 480) 0 0x8) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b114_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 114)) (place___rem_pio2_large.pc code 480)
      [0x48, 0x83, 0xE8, 0x08] (o_b114_0 place___rem_pio2_large)
      rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 481) := by
  have f0 := (spec_4883E808 (place___rem_pio2_large.pc code 480)).facts
  have r0 := (spec_4883E808 (place___rem_pio2_large.pc code 480)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 481) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b114_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 61 :=
  .letOp (n := 57) (.out (π.pc code 481) (cmpR32Imm8Effect (π.pc code 481) 4 13 0x1) (EffectPart.reads (.flag .ZF) [.gpr 13] []) (.flag .ZF)) #v[13]
    (.letOp (n := 58) (.out (π.pc code 481) (cmpR32Imm8Effect (π.pc code 481) 4 13 0x1) (EffectPart.reads (.flag .SF) [.gpr 13] []) (.flag .SF)) #v[13]
    (.letOp (n := 59) (.out (π.pc code 481) (cmpR32Imm8Effect (π.pc code 481) 4 13 0x1) (EffectPart.reads (.flag .OF) [.gpr 13] []) (.flag .OF)) #v[13]
    (.letOp (n := 60) (.exec (π.pc code 481) (fun s => s.RIP = (π.pc code 481)) (cmpR32Imm8Effect (π.pc code 481) 4 13 0x1) (Reg.operands [.gpr 13] [])) #v[13]
    (.nil))))

theorem instr_b114_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 481)
      [0x41, 0x83, 0xFD, 0x01] (o_b114_1 place___rem_pio2_large)
      rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 482) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 481) (fun s => s.RIP = (place___rem_pio2_large.pc code 481)) (cmpR32Imm8Effect (place___rem_pio2_large.pc code 481) 4 13 0x1)
      [.gpr 13] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place___rem_pio2_large.pc code 481) 4 13 0x1).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xFD, 0x01]) f1
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_rex_effect_step (place___rem_pio2_large.pc code 481) 0x41 0xfd 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_rex_effect_exact (place___rem_pio2_large.pc code 481) 0x41 0xfd 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 58) f1 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 59) f1 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 482) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b114 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.pure (condOp 15)) #v[57, 58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 113, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 115, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))

theorem last_b114 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 482)
      [0x7F, 0xD0] (t_b114 place___rem_pio2_large) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x7F, 0xD0])
    (fun _ => (jcc_rel8_effect_step (place___rem_pio2_large.pc code 482) 15 0xd0))
    (fun _ => (jcc_rel8_effect_exact (place___rem_pio2_large.pc code 482) 15 0xd0))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 61) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___rem_pio2_large.blockAddr code 113) (fall := place___rem_pio2_large.blockAddr code 115) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b115_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 483) (pxorXmmXmmEffect (π.pc code 483) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 483) (fun s => s.RIP = (π.pc code 483)) (pxorXmmXmmEffect (π.pc code 483) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.nil))

theorem instr_b115_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 115)) (place___rem_pio2_large.pc code 483)
      [0x66, 0x0F, 0xEF, 0xC0] (o_b115_0 place___rem_pio2_large)
      rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 484) := by
  have f0 := (spec_660FEFC0 (place___rem_pio2_large.pc code 483)).facts
  have r0 := (spec_660FEFC0 (place___rem_pio2_large.pc code 483)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 484) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b115_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 484) (testR8Imm8Effect (π.pc code 484) 7 0x1) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 484) (fun s => s.RIP = (π.pc code 484)) (testR8Imm8Effect (π.pc code 484) 7 0x1) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b115_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 484)
      [0x40, 0xF6, 0xC7, 0x01] (o_b115_1 place___rem_pio2_large)
      rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 57), (22, 22), (23, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 485) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 484) (fun s => s.RIP = (place___rem_pio2_large.pc code 484)) (testR8Imm8Effect (place___rem_pio2_large.pc code 484) 7 0x1)
      [.gpr 7] [] [.flags, .rip] :=
    ((testR8Imm8Effect_footprint (place___rem_pio2_large.pc code 484) 7 0x1).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x40, 0xF6, 0xC7, 0x01]) f1
    (fun tsc pf => (StepEffectAt.of_model (test_r8_imm8_effect_step (place___rem_pio2_large.pc code 484) 0x40 0xc7 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r8_imm8_effect_exact (place___rem_pio2_large.pc code 484) 0x40 0xc7 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 57), (22, 22), (23, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 485) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b115 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 118, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 57), (22, 22), (23, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 116, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 57), (22, 22), (23, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b115 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 57), (22, 22), (23, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 485)
      [0x75, 0x0F] (t_b115 place___rem_pio2_large) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x0F])
    (fun _ => (jcc_rel8_effect_step (place___rem_pio2_large.pc code 485) 5 0xf))
    (fun _ => (jcc_rel8_effect_exact (place___rem_pio2_large.pc code 485) 5 0xf))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___rem_pio2_large.blockAddr code 118) (fall := place___rem_pio2_large.blockAddr code 116) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b116_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 59 :=
  .letOp (n := 55) (.out (π.pc code 486) (cmpR32Imm8Effect (π.pc code 486) 3 7 0x1) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 56) (.out (π.pc code 486) (cmpR32Imm8Effect (π.pc code 486) 3 7 0x1) (EffectPart.reads (.flag .SF) [.gpr 7] []) (.flag .SF)) #v[7]
    (.letOp (n := 57) (.out (π.pc code 486) (cmpR32Imm8Effect (π.pc code 486) 3 7 0x1) (EffectPart.reads (.flag .OF) [.gpr 7] []) (.flag .OF)) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 486) (fun s => s.RIP = (π.pc code 486)) (cmpR32Imm8Effect (π.pc code 486) 3 7 0x1) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))))

theorem instr_b116_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 116)) (place___rem_pio2_large.pc code 486)
      [0x83, 0xFF, 0x01] (o_b116_0 place___rem_pio2_large)
      rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 487) := by
  have f0 := (spec_83FF01 (place___rem_pio2_large.pc code 486)).facts
  have r0 := (spec_83FF01 (place___rem_pio2_large.pc code 486)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 57) f0 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 487) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b116 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 120, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 117, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b116 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 487)
      [0x7E, 0x22] (t_b116 place___rem_pio2_large) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x7E, 0x22])
    (fun _ => (jcc_rel8_effect_step (place___rem_pio2_large.pc code 487) 14 0x22))
    (fun _ => (jcc_rel8_effect_exact (place___rem_pio2_large.pc code 487) 14 0x22))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___rem_pio2_large.blockAddr code 120) (fall := place___rem_pio2_large.blockAddr code 117) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b117_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 488) (addsdXmmM64Effect (π.pc code 488) 6 0 (.sib 8 (some 7) 3 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 8, .gpr 7] []) (.reg (.mxcsr))) #v[23, 39, 8, 7]
    (.letOp (n := 56) (.out (π.pc code 488) (addsdXmmM64Effect (π.pc code 488) 6 0 (.sib 8 (some 7) 3 .none)) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 8, .gpr 7] []) (.reg (.xmm 0))) #v[23, 39, 8, 7]
    (.letOp (n := 57) (.exec (π.pc code 488) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 488) (fun s => AddrMode.addr (.sib 8 (some 7) 3 .none) s ((π.pc code 488) + BitVec.ofNat 64 6)) 8))) (addsdXmmM64Effect (π.pc code 488) 6 0 (.sib 8 (some 7) 3 .none)) (Reg.operands [.xmm 0, .mxcsr, .gpr 8, .gpr 7] [])) #v[23, 39, 8, 7]
    (.nil)))

theorem instr_b117_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 117)) (place___rem_pio2_large.pc code 488)
      [0xF2, 0x41, 0x0F, 0x58, 0x04, 0xF8] (o_b117_0 place___rem_pio2_large)
      rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 489) := by
  have f0 := (spec_F2410F5804F8 (place___rem_pio2_large.pc code 488)).facts
  have r0 := (spec_F2410F5804F8 (place___rem_pio2_large.pc code 488)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 489) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b117 (π : Placement) : Body LinuxUser.KernelData 58 :=
  .letOp (n := 58) (.out (π.pc code 489) (subR64Imm8Effect (π.pc code 489) 7 0x1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 59) (.exec (π.pc code 489) (fun s => s.RIP = (π.pc code 489)) (subR64Imm8Effect (π.pc code 489) 7 0x1) (Reg.operands [.gpr 7] [])) #v[7]
    (.terminate (.br ⟨.local 118, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩)))

theorem last_b117 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 489)
      [0x48, 0x83, 0xEF, 0x01] (t_b117 place___rem_pio2_large) := by
  have f1 := (spec_4883EF01 (place___rem_pio2_large.pc code 489)).facts
  have r1 := (spec_4883EF01 (place___rem_pio2_large.pc code 489)).run cm blockCode
  refine InstrLast.ofInside (n := 58) (InstrLastInside.out (n := 58) f1 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 59) (ρ' := rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___rem_pio2_large.pc code 490)) f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 60) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b118_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 59 :=
  .letOp (n := 55) (.out (π.pc code 490) (cmpR32Imm8Effect (π.pc code 490) 3 7 0x1) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 56) (.out (π.pc code 490) (cmpR32Imm8Effect (π.pc code 490) 3 7 0x1) (EffectPart.reads (.flag .SF) [.gpr 7] []) (.flag .SF)) #v[7]
    (.letOp (n := 57) (.out (π.pc code 490) (cmpR32Imm8Effect (π.pc code 490) 3 7 0x1) (EffectPart.reads (.flag .OF) [.gpr 7] []) (.flag .OF)) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 490) (fun s => s.RIP = (π.pc code 490)) (cmpR32Imm8Effect (π.pc code 490) 3 7 0x1) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))))

theorem instr_b118_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 118)) (place___rem_pio2_large.pc code 490)
      [0x83, 0xFF, 0x01] (o_b118_0 place___rem_pio2_large)
      rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 491) := by
  have f0 := (spec_83FF01 (place___rem_pio2_large.pc code 490)).facts
  have r0 := (spec_83FF01 (place___rem_pio2_large.pc code 490)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 57) f0 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 491) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b118 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 120, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 119, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b118 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 491)
      [0x7E, 0x13] (t_b118 place___rem_pio2_large) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x7E, 0x13])
    (fun _ => (jcc_rel8_effect_step (place___rem_pio2_large.pc code 491) 14 0x13))
    (fun _ => (jcc_rel8_effect_exact (place___rem_pio2_large.pc code 491) 14 0x13))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___rem_pio2_large.blockAddr code 120) (fall := place___rem_pio2_large.blockAddr code 119) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b119_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 492) (addsdXmmM64Effect (π.pc code 492) 6 0 (.sib 8 (some 7) 3 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 8, .gpr 7] []) (.reg (.mxcsr))) #v[23, 39, 8, 7]
    (.letOp (n := 56) (.out (π.pc code 492) (addsdXmmM64Effect (π.pc code 492) 6 0 (.sib 8 (some 7) 3 .none)) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 8, .gpr 7] []) (.reg (.xmm 0))) #v[23, 39, 8, 7]
    (.letOp (n := 57) (.exec (π.pc code 492) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 492) (fun s => AddrMode.addr (.sib 8 (some 7) 3 .none) s ((π.pc code 492) + BitVec.ofNat 64 6)) 8))) (addsdXmmM64Effect (π.pc code 492) 6 0 (.sib 8 (some 7) 3 .none)) (Reg.operands [.xmm 0, .mxcsr, .gpr 8, .gpr 7] [])) #v[23, 39, 8, 7]
    (.nil)))

theorem instr_b119_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 119)) (place___rem_pio2_large.pc code 492)
      [0xF2, 0x41, 0x0F, 0x58, 0x04, 0xF8] (o_b119_0 place___rem_pio2_large)
      rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 493) := by
  have f0 := (spec_F2410F5804F8 (place___rem_pio2_large.pc code 492)).facts
  have r0 := (spec_F2410F5804F8 (place___rem_pio2_large.pc code 492)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 493) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b119_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 61 :=
  .letOp (n := 58) (.out (π.pc code 493) (addsdXmmM64Effect (π.pc code 493) 7 0 (.sib 8 (some 7) 3 (.d8 0xf8))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 8, .gpr 7] []) (.reg (.mxcsr))) #v[56, 55, 8, 7]
    (.letOp (n := 59) (.out (π.pc code 493) (addsdXmmM64Effect (π.pc code 493) 7 0 (.sib 8 (some 7) 3 (.d8 0xf8))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 8, .gpr 7] []) (.reg (.xmm 0))) #v[56, 55, 8, 7]
    (.letOp (n := 60) (.exec (π.pc code 493) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 493) (fun s => AddrMode.addr (.sib 8 (some 7) 3 (.d8 0xf8)) s ((π.pc code 493) + BitVec.ofNat 64 7)) 8))) (addsdXmmM64Effect (π.pc code 493) 7 0 (.sib 8 (some 7) 3 (.d8 0xf8))) (Reg.operands [.xmm 0, .mxcsr, .gpr 8, .gpr 7] [])) #v[56, 55, 8, 7]
    (.nil)))

theorem instr_b119_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 493)
      [0xF2, 0x41, 0x0F, 0x58, 0x44, 0xF8, 0xF8] (o_b119_1 place___rem_pio2_large)
      rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 494) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 493) (FpMasked (ForAllInputs (DataLoadPre (place___rem_pio2_large.pc code 493) (fun s => AddrMode.addr (.sib 8 (some 7) 3 (.d8 0xf8)) s ((place___rem_pio2_large.pc code 493) + BitVec.ofNat 64 7)) 8))) (addsdXmmM64Effect (place___rem_pio2_large.pc code 493) 7 0 (.sib 8 (some 7) 3 (.d8 0xf8)))
      [.xmm 0, .mxcsr, .gpr 8, .gpr 7] [] [.mxcsr, .xmm 0, .rip] :=
    ((addsdXmmM64Effect_footprint (place___rem_pio2_large.pc code 493) 7 0 (.sib 8 (some 7) 3 (.d8 0xf8))).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x41, 0x0F, 0x58, 0x44, 0xF8, 0xF8]) f1
    (fun tsc pf => (StepEffectAt.of_fp fpSse2LoadPre (addsd_xmm_m64_rex_effect_step_data (place___rem_pio2_large.pc code 493) 0x41 (by kernel_decide) 0 (.sib 8 (some 7) 3 (.d8 0xf8)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) addsdXmmM64Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2LoadPre (addsd_xmm_m64_rex_effect_exact_data (place___rem_pio2_large.pc code 493) 0x41 (by kernel_decide) 0 (.sib 8 (some 7) 3 (.d8 0xf8)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) addsdXmmM64Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f1 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 59) f1 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 494) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b119_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 494) (subR64Imm8Effect (π.pc code 494) 7 0x2) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 62) (.exec (π.pc code 494) (fun s => s.RIP = (π.pc code 494)) (subR64Imm8Effect (π.pc code 494) 7 0x2) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b119_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 494)
      [0x48, 0x83, 0xEF, 0x02] (o_b119_2 place___rem_pio2_large)
      rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 495) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 494) (fun s => s.RIP = (place___rem_pio2_large.pc code 494)) (subR64Imm8Effect (place___rem_pio2_large.pc code 494) 7 0x2)
      [.gpr 7] [] [.reg 7, .flags, .rip] :=
    ((subR64Imm8Effect_footprint (place___rem_pio2_large.pc code 494) 7 0x2).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xEF, 0x02]) f2
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step (place___rem_pio2_large.pc code 494) 0x48 0xef 0x2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact (place___rem_pio2_large.pc code 494) 0x48 0xef 0x2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f2 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 495) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b119 (_π : Placement) : Body LinuxUser.KernelData 63 :=
  .terminate (.br ⟨.local 118, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)

theorem last_b119 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 495)
      [0xEB, 0xE8] (t_b119 place___rem_pio2_large) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0xE8])
    (fun hl => (jmp_rel8_effect_step_data (place___rem_pio2_large.pc code 495) 0xe8 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place___rem_pio2_large.pc code 495) 0xe8 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 63) r3 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___rem_pio2_large.blockAddr code 118) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b120_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 496) (movapdXmmM128Effect (π.pc code 496) 9 1 (.sib 4 none 0 (.d32 0x140))) (EffectPart.reads (.reg (.xmm 1)) [.gpr 4] []) (.reg (.xmm 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 496) (ForAllInputs (DataAlignedLoadPre (π.pc code 496) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x140)) s ((π.pc code 496) + BitVec.ofNat 64 9)) 16 16)) (movapdXmmM128Effect (π.pc code 496) 9 1 (.sib 4 none 0 (.d32 0x140))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b120_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 120)) (place___rem_pio2_large.pc code 496)
      [0x66, 0x0F, 0x28, 0x8C, 0x24, 0x40, 0x01, 0x00, 0x00] (o_b120_0 place___rem_pio2_large)
      rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 497) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 496) (ForAllInputs (DataAlignedLoadPre (place___rem_pio2_large.pc code 496) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x140)) s ((place___rem_pio2_large.pc code 496) + BitVec.ofNat 64 9)) 16 16)) (movapdXmmM128Effect (place___rem_pio2_large.pc code 496) 9 1 (.sib 4 none 0 (.d32 0x140)))
      [.gpr 4] [] [.xmm 1, .rip] :=
    ((movapdXmmM128Effect_footprint (place___rem_pio2_large.pc code 496) 9 1 (.sib 4 none 0 (.d32 0x140))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x28, 0x8C, 0x24, 0x40, 0x01, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movapd_xmm_m128_effect_step_data (place___rem_pio2_large.pc code 496) 1 (.sib 4 none 0 (.d32 0x140)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movapd_xmm_m128_effect_exact_data (place___rem_pio2_large.pc code 496) 1 (.sib 4 none 0 (.d32 0x140)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 497) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b120_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 497) (testR32R32Effect (π.pc code 497) 2 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[1, 1]
    (.letOp (n := 58) (.exec (π.pc code 497) (fun s => s.RIP = (π.pc code 497)) (testR32R32Effect (π.pc code 497) 2 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[1, 1]
    (.nil))

theorem instr_b120_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 497)
      [0x85, 0xC9] (o_b120_1 place___rem_pio2_large)
      rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 57), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 498) := by
  have f1 := (spec_85C9 (place___rem_pio2_large.pc code 497)).facts
  have r1 := (spec_85C9 (place___rem_pio2_large.pc code 497)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 57), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 498) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b120 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 122, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 57), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 121, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 57), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b120 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 57), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 498)
      [0x75, 0x12] (t_b120 place___rem_pio2_large) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x12])
    (fun _ => (jcc_rel8_effect_step (place___rem_pio2_large.pc code 498) 5 0x12))
    (fun _ => (jcc_rel8_effect_exact (place___rem_pio2_large.pc code 498) 5 0x12))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___rem_pio2_large.blockAddr code 122) (fall := place___rem_pio2_large.blockAddr code 121) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b121_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 499) (movR64M64Effect (π.pc code 499) 0 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 499) (ForAllInputs (DataLoadPre (π.pc code 499) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 499) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 499) 0 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b121_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 121)) (place___rem_pio2_large.pc code 499)
      [0x48, 0x8B, 0x44, 0x24, 0x38] (o_b121_0 place___rem_pio2_large)
      rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 500) := by
  have f0 := (spec_488B442438 (place___rem_pio2_large.pc code 499)).facts
  have r0 := (spec_488B442438 (place___rem_pio2_large.pc code 499)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 500) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b121_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 500) (ForAllInputs (DataStorePre (π.pc code 500) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 500) + BitVec.ofNat 64 3)) 16)) (movupsM128XmmEffect (π.pc code 500) 3 1 (.base 0 .none)) (Reg.operands [.xmm 1, .gpr 0] [])) #v[24, 55]
    (.nil)

theorem instr_b121_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 500)
      [0x0F, 0x11, 0x08] (o_b121_1 place___rem_pio2_large)
      rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 501) := by
  have f1 := (spec_0F1108 (place___rem_pio2_large.pc code 500)).facts
  have r1 := (spec_0F1108 (place___rem_pio2_large.pc code 500)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 501) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b121_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 59 :=
  .letOp (n := 58) (.exec (π.pc code 501) (ForAllInputs (DataStorePre (π.pc code 501) (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s ((π.pc code 501) + BitVec.ofNat 64 5)) 8)) (movsdM64XmmEffect (π.pc code 501) 5 0 (.base 0 (.d8 0x10))) (Reg.operands [.xmm 0, .gpr 0] [])) #v[23, 55]
    (.nil)

theorem instr_b121_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 501)
      [0xF2, 0x0F, 0x11, 0x40, 0x10] (o_b121_2 place___rem_pio2_large)
      rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 502) := by
  have f2 := (spec_F20F114010 (place___rem_pio2_large.pc code 501)).facts
  have r2 := (spec_F20F114010 (place___rem_pio2_large.pc code 501)).run cm blockCode
  exact InstrStepOn.ofInside (n := 58) (InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 502) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b121 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .terminate (.br ⟨.local 98, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)

theorem last_b121 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) rmap%[(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 502)
      [0xE9, 0xC3, 0xFE, 0xFF, 0xFF] (t_b121 place___rem_pio2_large) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xC3, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place___rem_pio2_large.pc code 502) 0xfffffec3 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___rem_pio2_large.pc code 502) 0xfffffec3 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 59) r3 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___rem_pio2_large.blockAddr code 98) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b122_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 503) (movsdXmmM64Effect (π.pc code 503) 8 2 (.rip (π.rel32 code 27))) (EffectPart.reads (.reg (.xmm 2)) [] []) (.reg (.xmm 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 503) (ForAllInputs (DataLoadPre (π.pc code 503) (fun s => AddrMode.addr (.rip (π.rel32 code 27)) s ((π.pc code 503) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 503) 8 2 (.rip (π.rel32 code 27))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b122_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 122)) (place___rem_pio2_large.pc code 503)
      [0xF2, 0x0F, 0x10, 0x15, 0x4C, 0x1F, 0x00, 0x00] (o_b122_0 place___rem_pio2_large)
      rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 504) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 503) (ForAllInputs (DataLoadPre (place___rem_pio2_large.pc code 503) (fun s => AddrMode.addr (.rip (place___rem_pio2_large.rel32 code 27)) s ((place___rem_pio2_large.pc code 503) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (place___rem_pio2_large.pc code 503) 8 2 (.rip (place___rem_pio2_large.rel32 code 27)))
      [] [] [.xmm 2, .rip] :=
    ((movsdXmmM64Effect_footprint (place___rem_pio2_large.pc code 503) 8 2 (.rip (place___rem_pio2_large.rel32 code 27))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x10, 0x15, 0x4C, 0x1F, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_step_data (place___rem_pio2_large.pc code 503) 2 (.rip (place___rem_pio2_large.rel32 code 27)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Load (fun _ => (movsd_xmm_m64_effect_exact_data (place___rem_pio2_large.pc code 503) 2 (.rip (place___rem_pio2_large.rel32 code 27)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 504) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b122_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 504) (movR64M64Effect (π.pc code 504) 0 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 504) (ForAllInputs (DataLoadPre (π.pc code 504) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 504) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 504) 0 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b122_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 504)
      [0x48, 0x8B, 0x44, 0x24, 0x38] (o_b122_1 place___rem_pio2_large)
      rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 505) := by
  have f1 := (spec_488B442438 (place___rem_pio2_large.pc code 504)).facts
  have r1 := (spec_488B442438 (place___rem_pio2_large.pc code 504)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 505) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b122_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 505) (xorpdXmmM128Effect (π.pc code 505) 8 0 (.rip (π.rel32 code 28))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[23]
    (.letOp (n := 60) (.exec (π.pc code 505) (ForAllInputs (DataAlignedLoadPre (π.pc code 505) (fun s => AddrMode.addr (.rip (π.rel32 code 28)) s ((π.pc code 505) + BitVec.ofNat 64 8)) 16 16)) (xorpdXmmM128Effect (π.pc code 505) 8 0 (.rip (π.rel32 code 28))) (Reg.operands [.xmm 0] [])) #v[23]
    (.nil))

theorem instr_b122_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 505)
      [0x66, 0x0F, 0x57, 0x05, 0x3F, 0x1F, 0x00, 0x00] (o_b122_2 place___rem_pio2_large)
      rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 506) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 505) (ForAllInputs (DataAlignedLoadPre (place___rem_pio2_large.pc code 505) (fun s => AddrMode.addr (.rip (place___rem_pio2_large.rel32 code 28)) s ((place___rem_pio2_large.pc code 505) + BitVec.ofNat 64 8)) 16 16)) (xorpdXmmM128Effect (place___rem_pio2_large.pc code 505) 8 0 (.rip (place___rem_pio2_large.rel32 code 28)))
      [.xmm 0] [] [.xmm 0, .rip] :=
    ((xorpdXmmM128Effect_footprint (place___rem_pio2_large.pc code 505) 8 0 (.rip (place___rem_pio2_large.rel32 code 28))).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x57, 0x05, 0x3F, 0x1F, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (xorpd_xmm_m128_effect_step_data (place___rem_pio2_large.pc code 505) 0 (.rip (place___rem_pio2_large.rel32 code 28)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (xorpd_xmm_m128_effect_exact_data (place___rem_pio2_large.pc code 505) 0 (.rip (place___rem_pio2_large.rel32 code 28)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 506) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b122_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 506) (unpcklpdXmmXmmEffect (π.pc code 506) 4 2 2) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 2] []) (.reg (.xmm 2))) #v[55, 55]
    (.letOp (n := 62) (.exec (π.pc code 506) (fun s => s.RIP = (π.pc code 506)) (unpcklpdXmmXmmEffect (π.pc code 506) 4 2 2) (Reg.operands [.xmm 2, .xmm 2] [])) #v[55, 55]
    (.nil))

theorem instr_b122_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 506)
      [0x66, 0x0F, 0x14, 0xD2] (o_b122_3 place___rem_pio2_large)
      rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (24, 24), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 507) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 506) (fun s => s.RIP = (place___rem_pio2_large.pc code 506)) (unpcklpdXmmXmmEffect (place___rem_pio2_large.pc code 506) 4 2 2)
      [.xmm 2, .xmm 2] [] [.xmm 2, .rip] :=
    ((unpcklpdXmmXmmEffect_footprint (place___rem_pio2_large.pc code 506) 4 2 2).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x14, 0xD2]) f3
    (fun tsc pf => (StepEffectAt.of_sse2 (unpcklpd_xmm_xmm_effect_step (place___rem_pio2_large.pc code 506) 0xd2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (unpcklpd_xmm_xmm_effect_exact (place___rem_pio2_large.pc code 506) 0xd2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.xmm 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (24, 24), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 507) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b122_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 507) (xorpdXmmXmmEffect (π.pc code 507) 4 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 2] []) (.reg (.xmm 1))) #v[24, 61]
    (.letOp (n := 64) (.exec (π.pc code 507) (fun s => s.RIP = (π.pc code 507)) (xorpdXmmXmmEffect (π.pc code 507) 4 1 2) (Reg.operands [.xmm 1, .xmm 2] [])) #v[24, 61]
    (.nil))

theorem instr_b122_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (24, 24), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 507)
      [0x66, 0x0F, 0x57, 0xCA] (o_b122_4 place___rem_pio2_large)
      rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (24, 63), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 508) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___rem_pio2_large.pc code 507) (fun s => s.RIP = (place___rem_pio2_large.pc code 507)) (xorpdXmmXmmEffect (place___rem_pio2_large.pc code 507) 4 1 2)
      [.xmm 1, .xmm 2] [] [.xmm 1, .rip] :=
    ((xorpdXmmXmmEffect_footprint (place___rem_pio2_large.pc code 507) 4 1 2).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x57, 0xCA]) f4
    (fun tsc pf => (StepEffectAt.of_sse2 (xorpd_xmm_xmm_effect_step (place___rem_pio2_large.pc code 507) 0xca (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (xorpd_xmm_xmm_effect_exact (place___rem_pio2_large.pc code 507) 0xca (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (24, 63), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 508) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b122_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 66 :=
  .letOp (n := 65) (.exec (π.pc code 508) (ForAllInputs (DataStorePre (π.pc code 508) (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s ((π.pc code 508) + BitVec.ofNat 64 5)) 8)) (movsdM64XmmEffect (π.pc code 508) 5 0 (.base 0 (.d8 0x10))) (Reg.operands [.xmm 0, .gpr 0] [])) #v[59, 57]
    (.nil)

theorem instr_b122_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (24, 63), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 508)
      [0xF2, 0x0F, 0x11, 0x40, 0x10] (o_b122_5 place___rem_pio2_large)
      rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (24, 63), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 509) := by
  have f5 := (spec_F20F114010 (place___rem_pio2_large.pc code 508)).facts
  have r5 := (spec_F20F114010 (place___rem_pio2_large.pc code 508)).run cm blockCode
  exact InstrStepOn.ofInside (n := 65) (InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (24, 63), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 509) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b122_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 67 :=
  .letOp (n := 66) (.exec (π.pc code 509) (ForAllInputs (DataStorePre (π.pc code 509) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 509) + BitVec.ofNat 64 3)) 16)) (movupsM128XmmEffect (π.pc code 509) 3 1 (.base 0 .none)) (Reg.operands [.xmm 1, .gpr 0] [])) #v[63, 57]
    (.nil)

theorem instr_b122_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (24, 63), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 509)
      [0x0F, 0x11, 0x08] (o_b122_6 place___rem_pio2_large)
      rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (24, 63), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 510) := by
  have f6 := (spec_0F1108 (place___rem_pio2_large.pc code 509)).facts
  have r6 := (spec_0F1108 (place___rem_pio2_large.pc code 509)).run cm blockCode
  exact InstrStepOn.ofInside (n := 66) (InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (24, 63), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___rem_pio2_large.pc code 510) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b122 (_π : Placement) : Body LinuxUser.KernelData 67 :=
  .terminate (.br ⟨.local 98, RegMap.args [(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (24, 63), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)

theorem last_b122 (cm blockCode : CodeMap) :
    InstrLast (n := 67) engineMachine cm blockCode (ReachedV engineMachine cm code place___rem_pio2_large ctx (ir place___rem_pio2_large)) rmap%[(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (24, 63), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___rem_pio2_large.pc code 510)
      [0xE9, 0x99, 0xFE, 0xFF, 0xFF] (t_b122 place___rem_pio2_large) := by
  have r7 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x99, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place___rem_pio2_large.pc code 510) 0xfffffe99 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___rem_pio2_large.pc code 510) 0xfffffe99 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 67) r7 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___rem_pio2_large.blockAddr code 98) (by kernel_rfl) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large
