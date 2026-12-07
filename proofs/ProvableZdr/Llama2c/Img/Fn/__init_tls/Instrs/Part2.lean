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

private theorem spec_4889C7 (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0xC7] (fun s => s.RIP = p) (movR64R64Effect p 7 0)
      [.gpr 0] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xC7]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x48 0xc7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x48 0xc7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 7 0).facts pre_rip)

noncomputable def t_b21 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.out (π.pc code 80) (callEffect (fun _ => (π.sym "__copy_tls")) (π.pc code 81)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 80) (ForAllInputs (DataPushPre (π.pc code 80))) (callEffect (fun _ => (π.sym "__copy_tls")) (π.pc code 81)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 81⟩) #v[]
    (.terminate (.call ⟨.fn "__copy_tls", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 22, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

theorem last_b21 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) (entryMap (live 21)) (place___init_tls.pc code 80)
      [0xE8, 0x0E, 0xFE, 0xFF, 0xFF] (t_b21 place___init_tls) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 80) (ForAllInputs (DataPushPre (place___init_tls.pc code 80))) (callEffect (fun _ => (place___init_tls.sym "__copy_tls")) (place___init_tls.pc code 81))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place___init_tls.pc code 80) (place___init_tls.sym "__copy_tls") (place___init_tls.pc code 81)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x0E, 0xFE, 0xFF, 0xFF]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place___init_tls.pc code 80) 0xfffffe0e (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place___init_tls.pc code 80) 0xfffffe0e (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 55) (InstrLastInside.out (n := 55) f0 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.sym "__copy_tls") f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 57) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b22_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 81) (ForAllInputs (DataStorePre (π.pc code 81) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 81) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 81) 0 (.base 0 .none)) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.nil)

theorem instr_b22_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 22)) (place___init_tls.pc code 81)
      [0x48, 0x89, 0x00] (o_b22_0 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 82) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 81) (ForAllInputs (DataStorePre (place___init_tls.pc code 81) (fun s => AddrMode.addr (.base 0 .none) s ((place___init_tls.pc code 81) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (place___init_tls.pc code 81) 0 (.base 0 .none))
      [.gpr 0, .gpr 0] [] [.rip] :=
    ((movM64R64Effect_footprint (place___init_tls.pc code 81) 0 (.base 0 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___init_tls.pc code 81) 0x48 (by kernel_decide) 0 (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___init_tls.pc code 81) 0x48 (by kernel_decide) 0 (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 82) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b22_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 82) (movqXmmR64Effect (π.pc code 82) 5 0 0) (EffectPart.reads (.reg (.xmm 0)) [.gpr 0] []) (.reg (.xmm 0))) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 82) (fun s => s.RIP = (π.pc code 82)) (movqXmmR64Effect (π.pc code 82) 5 0 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b22_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 82)
      [0x66, 0x48, 0x0F, 0x6E, 0xC0] (o_b22_1 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 83) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 82) (fun s => s.RIP = (place___init_tls.pc code 82)) (movqXmmR64Effect (place___init_tls.pc code 82) 5 0 0)
      [.gpr 0] [] [.xmm 0, .rip] :=
    ((movqXmmR64Effect_footprint (place___init_tls.pc code 82) 5 0 0).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x48, 0x0F, 0x6E, 0xC0]) f1
    (fun tsc pf => (StepEffectAt.of_sse2 (movq_xmm_r64_rex_effect_step (place___init_tls.pc code 82) 0x48 (by kernel_decide) 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (movq_xmm_r64_rex_effect_exact (place___init_tls.pc code 82) 0x48 (by kernel_decide) 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 83) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b22_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 83) (movR64R64Effect (π.pc code 83) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 83) (fun s => s.RIP = (π.pc code 83)) (movR64R64Effect (π.pc code 83) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b22_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 83)
      [0x48, 0x89, 0xC7] (o_b22_2 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 58), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 84) := by
  have f2 := (spec_4889C7 (place___init_tls.pc code 83)).facts
  have r2 := (spec_4889C7 (place___init_tls.pc code 83)).run cm blockCode
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 58), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 84) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b22_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 84) (movR64R64Effect (π.pc code 84) 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[0]
    (.letOp (n := 61) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (movR64R64Effect (π.pc code 84) 3 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b22_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 58), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 84)
      [0x48, 0x89, 0xC3] (o_b22_3 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 60), (4, 4), (5, 5), (6, 6), (7, 58), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 85) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 84) (fun s => s.RIP = (place___init_tls.pc code 84)) (movR64R64Effect (place___init_tls.pc code 84) 3 0)
      [.gpr 0] [] [.reg 3, .rip] :=
    ((movR64R64Effect_footprint (place___init_tls.pc code 84) 3 0).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xC3]) f3
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place___init_tls.pc code 84) 0x48 0xc3 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place___init_tls.pc code 84) 0x48 0xc3 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f3 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 60), (4, 4), (5, 5), (6, 6), (7, 58), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 85) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b22_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 64 :=
  .letOp (n := 62) (.out (π.pc code 85) (punpcklqdqXmmXmmEffect (π.pc code 85) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[56, 56]
    (.letOp (n := 63) (.exec (π.pc code 85) (fun s => s.RIP = (π.pc code 85)) (punpcklqdqXmmXmmEffect (π.pc code 85) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[56, 56]
    (.nil))

theorem instr_b22_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 60), (4, 4), (5, 5), (6, 6), (7, 58), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 85)
      [0x66, 0x0F, 0x6C, 0xC0] (o_b22_4 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 60), (4, 4), (5, 5), (6, 6), (7, 58), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 86) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 85) (fun s => s.RIP = (place___init_tls.pc code 85)) (punpcklqdqXmmXmmEffect (place___init_tls.pc code 85) 4 0 0)
      [.xmm 0, .xmm 0] [] [.xmm 0, .rip] :=
    ((punpcklqdqXmmXmmEffect_footprint (place___init_tls.pc code 85) 4 0 0).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6C, 0xC0]) f4
    (fun tsc pf => (StepEffectAt.of_sse2 (punpcklqdq_xmm_xmm_effect_step (place___init_tls.pc code 85) 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (punpcklqdq_xmm_xmm_effect_exact (place___init_tls.pc code 85) 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 62) (InstrInsideOn.out (n := 62) f4 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 60), (4, 4), (5, 5), (6, 6), (7, 58), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 86) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b22_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 65 :=
  .letOp (n := 64) (.exec (π.pc code 86) (ForAllInputs (DataAlignedStorePre (π.pc code 86) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 86) + BitVec.ofNat 64 4)) 16 16)) (movapsM128XmmEffect (π.pc code 86) 4 0 (.sib 4 none 0 .none)) (Reg.operands [.xmm 0, .gpr 4] [])) #v[62, 4]
    (.nil)

theorem instr_b22_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 60), (4, 4), (5, 5), (6, 6), (7, 58), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 86)
      [0x0F, 0x29, 0x04, 0x24] (o_b22_5 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 60), (4, 4), (5, 5), (6, 6), (7, 58), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 87) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 86) (ForAllInputs (DataAlignedStorePre (place___init_tls.pc code 86) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((place___init_tls.pc code 86) + BitVec.ofNat 64 4)) 16 16)) (movapsM128XmmEffect (place___init_tls.pc code 86) 4 0 (.sib 4 none 0 .none))
      [.xmm 0, .gpr 4] [] [.rip] :=
    ((movapsM128XmmEffect_footprint (place___init_tls.pc code 86) 4 0 (.sib 4 none 0 .none)).facts (ForAllInputs.of_stateOf (DataAlignedStorePre.of_addr rfl)))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x29, 0x04, 0x24]) f5
    (fun tsc pf => (StepEffectAt.of_sseAlignedStore (fun _ => (movaps_m128_xmm_effect_step_data (place___init_tls.pc code 86) 0 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseAlignedStore (fun _ => (movaps_m128_xmm_effect_exact_data (place___init_tls.pc code 86) 0 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 64) (InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 60), (4, 4), (5, 5), (6, 6), (7, 58), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 87) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b22 (π : Placement) : Body LinuxUser.KernelData 65 :=
  .letOp (n := 65) (.out (π.pc code 87) (callEffect (fun _ => (π.sym "__set_thread_area")) (π.pc code 88)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 87) (ForAllInputs (DataPushPre (π.pc code 87))) (callEffect (fun _ => (π.sym "__set_thread_area")) (π.pc code 88)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.const ⟨64, π.pc code 88⟩) #v[]
    (.terminate (.call ⟨.fn "__set_thread_area", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 60), (4, 65), (5, 5), (6, 6), (7, 58), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ { target := .local 23, kept := #v[], arity := rfl, guard := some (Fin.last 67) }))))

theorem last_b22 (cm blockCode : CodeMap) :
    InstrLast (n := 65) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) rmap%[(0, 0), (1, 1), (2, 2), (3, 60), (4, 4), (5, 5), (6, 6), (7, 58), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 87)
      [0xE8, 0xF9, 0x3F, 0x00, 0x00] (t_b22 place___init_tls) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 87) (ForAllInputs (DataPushPre (place___init_tls.pc code 87))) (callEffect (fun _ => (place___init_tls.sym "__set_thread_area")) (place___init_tls.pc code 88))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place___init_tls.pc code 87) (place___init_tls.sym "__set_thread_area") (place___init_tls.pc code 88)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xF9, 0x3F, 0x00, 0x00]) f6
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place___init_tls.pc code 87) 0x3ff9 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place___init_tls.pc code 87) 0x3ff9 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 65) (InstrLastInside.out (n := 65) f6 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 60), (4, 65), (5, 5), (6, 6), (7, 58), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.sym "__set_thread_area") f6 r6 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 67) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b23_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 88) (testR32R32Effect (π.pc code 88) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.out (π.pc code 88) (testR32R32Effect (π.pc code 88) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 57) (.exec (π.pc code 88) (fun s => s.RIP = (π.pc code 88)) (testR32R32Effect (π.pc code 88) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.nil)))

theorem instr_b23_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 23)) (place___init_tls.pc code 88)
      [0x85, 0xC0] (o_b23_0 place___init_tls)
      rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 89) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 88) (fun s => s.RIP = (place___init_tls.pc code 88)) (testR32R32Effect (place___init_tls.pc code 88) 2 0 0)
      [.gpr 0, .gpr 0] [] [.flags, .rip] :=
    ((testR32R32Effect_footprint (place___init_tls.pc code 88) 2 0 0).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x85, 0xC0]) f0
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step (place___init_tls.pc code 88) 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact (place___init_tls.pc code 88) 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 89) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b23 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .letOp (n := 58) (.pure (condOp 8)) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 30, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 24, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩))

theorem last_b23 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) rmap%[(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 89)
      [0x78, 0x71] (t_b23 place___init_tls) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x78, 0x71])
    (fun _ => (jcc_rel8_effect_step (place___init_tls.pc code 89) 8 0x71))
    (fun _ => (jcc_rel8_effect_exact (place___init_tls.pc code 89) 8 0x71))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 58) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___init_tls.blockAddr code 30) (fall := place___init_tls.blockAddr code 24) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b24 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.pure (condOp 5)) #v[19]
    (.terminate (.condBr (Fin.last 55) ⟨.local 26, RegMap.args (entryMap (live 24)) 56⟩ ⟨.local 25, RegMap.args (entryMap (live 24)) 56⟩))

theorem last_b24 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) (entryMap (live 24)) (place___init_tls.pc code 90)
      [0x75, 0x07] (t_b24 place___init_tls) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x07])
    (fun _ => (jcc_rel8_effect_step (place___init_tls.pc code 90) 5 0x7))
    (fun _ => (jcc_rel8_effect_exact (place___init_tls.pc code 90) 5 0x7))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 55) r0 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___init_tls.blockAddr code 26) (fall := place___init_tls.blockAddr code 25) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b25 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.exec (π.pc code 91) (ForAllInputs (DataStorePre (π.pc code 91) (fun s => AddrMode.addr (.rip (π.rel32 code 16)) s ((π.pc code 91) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 91) (.rip (π.rel32 code 16)) 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 26, RegMap.args [(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

theorem last_b25 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) (entryMap (live 25)) (place___init_tls.pc code 91)
      [0xC6, 0x05, 0xFA, 0xA8, 0x00, 0x00, 0x01] (t_b25 place___init_tls) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 91) (ForAllInputs (DataStorePre (place___init_tls.pc code 91) (fun s => AddrMode.addr (.rip (place___init_tls.rel32 code 16)) s ((place___init_tls.pc code 91) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (place___init_tls.pc code 91) (.rip (place___init_tls.rel32 code 16)) 0x1)
      [] [] [.rip] :=
    ((movM8Imm8Effect_footprint (place___init_tls.pc code 91) (.rip (place___init_tls.rel32 code 16)) 0x1).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC6, 0x05, 0xFA, 0xA8, 0x00, 0x00, 0x01]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data (place___init_tls.pc code 91) (.rip (place___init_tls.rel32 code 16)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data (place___init_tls.pc code 91) (.rip (place___init_tls.rel32 code 16)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrLast.ofInside (n := 55) (InstrLastInside.exec (n := 55) (ρ' := rmap%[(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___init_tls.pc code 92)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 56) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b26_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 92) (ForAllInputs (DataStorePre (π.pc code 92) (fun s => AddrMode.addr (.base 3 (.d8 0x38)) s ((π.pc code 92) + BitVec.ofNat 64 7)) 4)) (movM32Imm32Effect (π.pc code 92) 7 (.base 3 (.d8 0x38)) 0x2) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil)

theorem instr_b26_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 26)) (place___init_tls.pc code 92)
      [0xC7, 0x43, 0x38, 0x02, 0x00, 0x00, 0x00] (o_b26_0 place___init_tls)
      rmap%[(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 93) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 92) (ForAllInputs (DataStorePre (place___init_tls.pc code 92) (fun s => AddrMode.addr (.base 3 (.d8 0x38)) s ((place___init_tls.pc code 92) + BitVec.ofNat 64 7)) 4)) (movM32Imm32Effect (place___init_tls.pc code 92) 7 (.base 3 (.d8 0x38)) 0x2)
      [.gpr 3] [] [.rip] :=
    ((movM32Imm32Effect_footprint (place___init_tls.pc code 92) 7 (.base 3 (.d8 0x38)) 0x2).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC7, 0x43, 0x38, 0x02, 0x00, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data (place___init_tls.pc code 92) (.base 3 (.d8 0x38)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x2)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_imm32_effect_exact_data (place___init_tls.pc code 92) (.base 3 (.d8 0x38)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x2)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 93) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b26_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 93) (movR32Imm32Effect (π.pc code 93) 5 0 0xda) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 93) (fun s => s.RIP = (π.pc code 93)) (movR32Imm32Effect (π.pc code 93) 5 0 0xda) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b26_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 93)
      [0xB8, 0xDA, 0x00, 0x00, 0x00] (o_b26_1 place___init_tls)
      rmap%[(0, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 94) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 93) (fun s => s.RIP = (place___init_tls.pc code 93)) (movR32Imm32Effect (place___init_tls.pc code 93) 5 0 0xda)
      [] [] [.reg 0, .rip] :=
    ((movR32Imm32Effect_footprint (place___init_tls.pc code 93) 5 0 0xda).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xB8, 0xDA, 0x00, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place___init_tls.pc code 93) 0xb8 (by kernel_decide) 0xda) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place___init_tls.pc code 93) 0xb8 (by kernel_decide) 0xda) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 94) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b26 (π : Placement) : Body LinuxUser.KernelData 58 :=
  .letOp (n := 58) (.out (π.pc code 94) (leaR64Effect (π.pc code 94) 7 (.rip (π.rel32 code 17))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 94) (fun s => s.RIP = (π.pc code 94)) (leaR64Effect (π.pc code 94) 7 (.rip (π.rel32 code 17))) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 27, RegMap.args [(0, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 58), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩)))

theorem last_b26 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) rmap%[(0, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 94)
      [0x48, 0x8D, 0x3D, 0x37, 0xB7, 0x00, 0x00] (t_b26 place___init_tls) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 94) (fun s => s.RIP = (place___init_tls.pc code 94)) (leaR64Effect (place___init_tls.pc code 94) 7 (.rip (place___init_tls.rel32 code 17)))
      [] [] [.reg 7, .rip] :=
    ((leaR64Effect_footprint (place___init_tls.pc code 94) 7 (.rip (place___init_tls.rel32 code 17))).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x3D, 0x37, 0xB7, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place___init_tls.pc code 94) 0x48 (by kernel_decide) 7 (.rip (place___init_tls.rel32 code 17)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place___init_tls.pc code 94) 0x48 (by kernel_decide) 7 (.rip (place___init_tls.rel32 code 17)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 58) (InstrLastInside.out (n := 58) f2 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 59) (ρ' := rmap%[(0, 56), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 58), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___init_tls.pc code 95)) f2 r2 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 60) (by kernel_rfl) (by kernel_decide))

noncomputable def t_b27 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 27)) 55⟩ { target := .local 28, kept := #v[], arity := rfl, guard := none })

noncomputable def o_b28_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 96) (ForAllInputs (DataStorePre (π.pc code 96) (fun s => AddrMode.addr (.base 3 (.d8 0x30)) s ((π.pc code 96) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 96) 0 (.base 3 (.d8 0x30))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.nil)

theorem instr_b28_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 28)) (place___init_tls.pc code 96)
      [0x89, 0x43, 0x30] (o_b28_0 place___init_tls)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 97) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 96) (ForAllInputs (DataStorePre (place___init_tls.pc code 96) (fun s => AddrMode.addr (.base 3 (.d8 0x30)) s ((place___init_tls.pc code 96) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (place___init_tls.pc code 96) 0 (.base 3 (.d8 0x30)))
      [.gpr 0, .gpr 3] [] [.rip] :=
    ((movM32R32LowEffect_footprint (place___init_tls.pc code 96) 0 (.base 3 (.d8 0x30))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x43, 0x30]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data (place___init_tls.pc code 96) 0 (.base 3 (.d8 0x30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data (place___init_tls.pc code 96) 0 (.base 3 (.d8 0x30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 97) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b28_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 97) (leaR64Effect (π.pc code 97) 0 (.rip (π.rel32 code 18))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 97) (fun s => s.RIP = (π.pc code 97)) (leaR64Effect (π.pc code 97) 0 (.rip (π.rel32 code 18))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b28_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 97)
      [0x48, 0x8D, 0x05, 0x13, 0xA9, 0x00, 0x00] (o_b28_1 place___init_tls)
      rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 98) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 97) (fun s => s.RIP = (place___init_tls.pc code 97)) (leaR64Effect (place___init_tls.pc code 97) 0 (.rip (place___init_tls.rel32 code 18)))
      [] [] [.reg 0, .rip] :=
    ((leaR64Effect_footprint (place___init_tls.pc code 97) 0 (.rip (place___init_tls.rel32 code 18))).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x05, 0x13, 0xA9, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place___init_tls.pc code 97) 0x48 (by kernel_decide) 0 (.rip (place___init_tls.rel32 code 18)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place___init_tls.pc code 97) 0x48 (by kernel_decide) 0 (.rip (place___init_tls.rel32 code 18)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 98) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b28_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 98) (movdqaXmmM128Effect (π.pc code 98) 5 1 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.xmm 1)) [.gpr 4] []) (.reg (.xmm 1))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 98) (ForAllInputs (DataAlignedLoadPre (π.pc code 98) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 98) + BitVec.ofNat 64 5)) 16 16)) (movdqaXmmM128Effect (π.pc code 98) 5 1 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b28_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 98)
      [0x66, 0x0F, 0x6F, 0x0C, 0x24] (o_b28_2 place___init_tls)
      rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 99) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 98) (ForAllInputs (DataAlignedLoadPre (place___init_tls.pc code 98) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((place___init_tls.pc code 98) + BitVec.ofNat 64 5)) 16 16)) (movdqaXmmM128Effect (place___init_tls.pc code 98) 5 1 (.sib 4 none 0 .none))
      [.gpr 4] [] [.xmm 1, .rip] :=
    ((movdqaXmmM128Effect_footprint (place___init_tls.pc code 98) 5 1 (.sib 4 none 0 .none)).facts (ForAllInputs.of_stateOf (DataAlignedLoadPre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0x6F, 0x0C, 0x24]) f2
    (fun tsc pf => (StepEffectAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_step_data (place___init_tls.pc code 98) 1 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2AlignedLoad (fun _ => (movdqa_xmm_m128_effect_exact_data (place___init_tls.pc code 98) 1 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 99) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b28_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 61 :=
  .letOp (n := 60) (.exec (π.pc code 99) (ForAllInputs (DataStorePre (π.pc code 99) (fun s => AddrMode.addr (.base 3 (.d32 0xa8)) s ((π.pc code 99) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 99) 0 (.base 3 (.d32 0xa8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[56, 3]
    (.nil)

theorem instr_b28_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 99)
      [0x48, 0x89, 0x83, 0xA8, 0x00, 0x00, 0x00] (o_b28_3 place___init_tls)
      rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 100) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 99) (ForAllInputs (DataStorePre (place___init_tls.pc code 99) (fun s => AddrMode.addr (.base 3 (.d32 0xa8)) s ((place___init_tls.pc code 99) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (place___init_tls.pc code 99) 0 (.base 3 (.d32 0xa8)))
      [.gpr 0, .gpr 3] [] [.rip] :=
    ((movM64R64Effect_footprint (place___init_tls.pc code 99) 0 (.base 3 (.d32 0xa8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x83, 0xA8, 0x00, 0x00, 0x00]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___init_tls.pc code 99) 0x48 (by kernel_decide) 0 (.base 3 (.d32 0xa8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___init_tls.pc code 99) 0x48 (by kernel_decide) 0 (.base 3 (.d32 0xa8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 60) (InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 100) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b28_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 100) (leaR64Effect (π.pc code 100) 0 (.base 3 (.d32 0x88))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 62) (.exec (π.pc code 100) (fun s => s.RIP = (π.pc code 100)) (leaR64Effect (π.pc code 100) 0 (.base 3 (.d32 0x88))) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b28_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 100)
      [0x48, 0x8D, 0x83, 0x88, 0x00, 0x00, 0x00] (o_b28_4 place___init_tls)
      rmap%[(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 101) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 100) (fun s => s.RIP = (place___init_tls.pc code 100)) (leaR64Effect (place___init_tls.pc code 100) 0 (.base 3 (.d32 0x88)))
      [.gpr 3] [] [.reg 0, .rip] :=
    ((leaR64Effect_footprint (place___init_tls.pc code 100) 0 (.base 3 (.d32 0x88))).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x83, 0x88, 0x00, 0x00, 0x00]) f4
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place___init_tls.pc code 100) 0x48 (by kernel_decide) 0 (.base 3 (.d32 0x88)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place___init_tls.pc code 100) 0x48 (by kernel_decide) 0 (.base 3 (.d32 0x88)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f4 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 101) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b28_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 64 :=
  .letOp (n := 63) (.exec (π.pc code 101) (ForAllInputs (DataStorePre (π.pc code 101) (fun s => AddrMode.addr (.base 3 (.d32 0x88)) s ((π.pc code 101) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 101) 0 (.base 3 (.d32 0x88))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[61, 3]
    (.nil)

theorem instr_b28_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 101)
      [0x48, 0x89, 0x83, 0x88, 0x00, 0x00, 0x00] (o_b28_5 place___init_tls)
      rmap%[(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 102) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 101) (ForAllInputs (DataStorePre (place___init_tls.pc code 101) (fun s => AddrMode.addr (.base 3 (.d32 0x88)) s ((place___init_tls.pc code 101) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (place___init_tls.pc code 101) 0 (.base 3 (.d32 0x88)))
      [.gpr 0, .gpr 3] [] [.rip] :=
    ((movM64R64Effect_footprint (place___init_tls.pc code 101) 0 (.base 3 (.d32 0x88))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x83, 0x88, 0x00, 0x00, 0x00]) f5
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___init_tls.pc code 101) 0x48 (by kernel_decide) 0 (.base 3 (.d32 0x88)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___init_tls.pc code 101) 0x48 (by kernel_decide) 0 (.base 3 (.d32 0x88)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 63) (InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 102) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b28_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 64 66 :=
  .letOp (n := 64) (.out (π.pc code 102) (movR64M64Effect (π.pc code 102) 0 (.rip (π.rel32 code 19))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 65) (.exec (π.pc code 102) (ForAllInputs (DataLoadPre (π.pc code 102) (fun s => AddrMode.addr (.rip (π.rel32 code 19)) s ((π.pc code 102) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 102) 0 (.rip (π.rel32 code 19))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b28_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 64) engineMachine cm blockCode rmap%[(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 102)
      [0x48, 0x8B, 0x05, 0x8A, 0xA8, 0x00, 0x00] (o_b28_6 place___init_tls)
      rmap%[(0, 64), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 103) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 102) (ForAllInputs (DataLoadPre (place___init_tls.pc code 102) (fun s => AddrMode.addr (.rip (place___init_tls.rel32 code 19)) s ((place___init_tls.pc code 102) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (place___init_tls.pc code 102) 0 (.rip (place___init_tls.rel32 code 19)))
      [] [] [.reg 0, .rip] :=
    ((movR64M64Effect_footprint (place___init_tls.pc code 102) 0 (.rip (place___init_tls.rel32 code 19))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x05, 0x8A, 0xA8, 0x00, 0x00]) f6
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place___init_tls.pc code 102) 0x48 (by kernel_decide) 0 (.rip (place___init_tls.rel32 code 19)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place___init_tls.pc code 102) 0x48 (by kernel_decide) 0 (.rip (place___init_tls.rel32 code 19)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 64) (InstrInsideOn.out (n := 64) f6 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 64), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 103) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b28_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 67 :=
  .letOp (n := 66) (.exec (π.pc code 103) (ForAllInputs (DataStorePre (π.pc code 103) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((π.pc code 103) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 103) 4 1 (.base 3 (.d8 0x10))) (Reg.operands [.xmm 1, .gpr 3] [])) #v[58, 3]
    (.nil)

theorem instr_b28_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 64), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 103)
      [0x0F, 0x11, 0x4B, 0x10] (o_b28_7 place___init_tls)
      rmap%[(0, 64), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 104) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 103) (ForAllInputs (DataStorePre (place___init_tls.pc code 103) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((place___init_tls.pc code 103) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (place___init_tls.pc code 103) 4 1 (.base 3 (.d8 0x10)))
      [.xmm 1, .gpr 3] [] [.rip] :=
    ((movupsM128XmmEffect_footprint (place___init_tls.pc code 103) 4 1 (.base 3 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x11, 0x4B, 0x10]) f7
    (fun tsc pf => (StepEffectAt.of_sseStore (fun _ => (movups_m128_xmm_effect_step_data (place___init_tls.pc code 103) 1 (.base 3 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sseStore (fun _ => (movups_m128_xmm_effect_exact_data (place___init_tls.pc code 103) 1 (.base 3 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 66) (InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 64), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 104) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b28_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 68 :=
  .letOp (n := 67) (.exec (π.pc code 104) (ForAllInputs (DataStorePre (π.pc code 104) (fun s => AddrMode.addr (.base 3 (.d8 0x20)) s ((π.pc code 104) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 104) 0 (.base 3 (.d8 0x20))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[64, 3]
    (.nil)

theorem instr_b28_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 64), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 104)
      [0x48, 0x89, 0x43, 0x20] (o_b28_8 place___init_tls)
      rmap%[(0, 64), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 105) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 104) (ForAllInputs (DataStorePre (place___init_tls.pc code 104) (fun s => AddrMode.addr (.base 3 (.d8 0x20)) s ((place___init_tls.pc code 104) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (place___init_tls.pc code 104) 0 (.base 3 (.d8 0x20)))
      [.gpr 0, .gpr 3] [] [.rip] :=
    ((movM64R64Effect_footprint (place___init_tls.pc code 104) 0 (.base 3 (.d8 0x20))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x43, 0x20]) f8
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___init_tls.pc code 104) 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___init_tls.pc code 104) 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 67) (InstrInsideOn.exec (n := 67) (ρ' := rmap%[(0, 64), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 105) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b28_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 68 70 :=
  .letOp (n := 68) (.out (π.pc code 105) (addR64Imm8Effect (π.pc code 105) 4 0x10) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 69) (.exec (π.pc code 105) (fun s => s.RIP = (π.pc code 105)) (addR64Imm8Effect (π.pc code 105) 4 0x10) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b28_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 68) engineMachine cm blockCode rmap%[(0, 64), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 105)
      [0x48, 0x83, 0xC4, 0x10] (o_b28_9 place___init_tls)
      rmap%[(0, 64), (1, 1), (2, 2), (3, 3), (4, 68), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 106) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 105) (fun s => s.RIP = (place___init_tls.pc code 105)) (addR64Imm8Effect (place___init_tls.pc code 105) 4 0x10)
      [.gpr 4] [] [.reg 4, .flags, .rip] :=
    ((addR64Imm8Effect_footprint (place___init_tls.pc code 105) 4 0x10).facts pre_rip)
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xC4, 0x10]) f9
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step (place___init_tls.pc code 105) 0x48 0xc4 0x10 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact (place___init_tls.pc code 105) 0x48 0xc4 0x10 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 68) (InstrInsideOn.out (n := 68) f9 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 64), (1, 1), (2, 2), (3, 3), (4, 68), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 106) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b28_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 70 73 :=
  .letOp (n := 70) (.out (π.pc code 106) (popR64Effect (π.pc code 106) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[68]
    (.letOp (n := 71) (.out (π.pc code 106) (popR64Effect (π.pc code 106) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[68]
    (.letOp (n := 72) (.exec (π.pc code 106) (ForAllInputs (DataPopPre (π.pc code 106))) (popR64Effect (π.pc code 106) 1 3) (Reg.operands [.gpr 4] [])) #v[68]
    (.nil)))

theorem instr_b28_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 70) engineMachine cm blockCode rmap%[(0, 64), (1, 1), (2, 2), (3, 3), (4, 68), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 106)
      [0x5B] (o_b28_10 place___init_tls)
      rmap%[(0, 64), (1, 1), (2, 2), (3, 70), (4, 71), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 107) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 106) (ForAllInputs (DataPopPre (place___init_tls.pc code 106))) (popR64Effect (place___init_tls.pc code 106) 1 3)
      [.gpr 4] [] [.reg 3, .reg 4, .rip] :=
    ((popR64Effect_footprint (place___init_tls.pc code 106) 1 3).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x5B]) f10
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data (place___init_tls.pc code 106) 0x5b (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data (place___init_tls.pc code 106) 0x5b (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 70) (InstrInsideOn.out (n := 70) f10 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 71) f10 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 64), (1, 1), (2, 2), (3, 70), (4, 71), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 107) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b28 (π : Placement) : Body LinuxUser.KernelData 73 :=
  .letOp (n := 73) (.out (π.pc code 107) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[71]
    (.letOp (n := 74) (.out (π.pc code 107) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[71]
    (.letOp (n := 75) (.exec (π.pc code 107) (ForAllInputs (DataRetPre (π.pc code 107))) (retEffect) (Reg.operands [.gpr 4] [])) #v[71]
    (.terminate (.ret (RegMap.args [(0, 64), (1, 1), (2, 2), (3, 70), (4, 74), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76) (some ⟨73, by decide⟩)))))

theorem last_b28 (cm blockCode : CodeMap) :
    InstrLast (n := 73) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) rmap%[(0, 64), (1, 1), (2, 2), (3, 70), (4, 71), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 107)
      [0xC3] (t_b28 place___init_tls) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 107) (ForAllInputs (DataRetPre (place___init_tls.pc code 107))) (retEffect)
      [.gpr 4] [] [.reg 4, .rip] :=
    ((retEffect_footprint (place___init_tls.pc code 107)).facts (ForAllInputs.of_stateOf (DataRetPre.of_stateOf (by lift_reads))))
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC3]) f11
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (ret_effect_step_data (place___init_tls.pc code 107))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (ret_effect_exact_data (place___init_tls.pc code 107))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 73) (InstrLastInside.out (n := 73) f11 (.target) trivial (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 74) f11 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact VM.InstrLastInside.ret (n := 75) (ρ' := rmap%[(0, 64), (1, 1), (2, 2), (3, 70), (4, 74), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) f11 r11 (by kernel_decide) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b29_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 108) (movR64M64Effect (π.pc code 108) 2 (.rip (π.rel32 code 20))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 108) (ForAllInputs (DataLoadPre (π.pc code 108) (fun s => AddrMode.addr (.rip (π.rel32 code 20)) s ((π.pc code 108) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 108) 2 (.rip (π.rel32 code 20))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b29_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 29)) (place___init_tls.pc code 108)
      [0x48, 0x8B, 0x15, 0x7D, 0xB5, 0x00, 0x00] (o_b29_0 place___init_tls)
      rmap%[(2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 109) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 108) (ForAllInputs (DataLoadPre (place___init_tls.pc code 108) (fun s => AddrMode.addr (.rip (place___init_tls.rel32 code 20)) s ((place___init_tls.pc code 108) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (place___init_tls.pc code 108) 2 (.rip (place___init_tls.rel32 code 20)))
      [] [] [.reg 2, .rip] :=
    ((movR64M64Effect_footprint (place___init_tls.pc code 108) 2 (.rip (place___init_tls.rel32 code 20))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x15, 0x7D, 0xB5, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place___init_tls.pc code 108) 0x48 (by kernel_decide) 2 (.rip (place___init_tls.rel32 code 20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place___init_tls.pc code 108) 0x48 (by kernel_decide) 2 (.rip (place___init_tls.rel32 code 20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 109) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b29_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 109) (movR64M64Effect (π.pc code 109) 6 (.rip (π.rel32 code 21))) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 109) (ForAllInputs (DataLoadPre (π.pc code 109) (fun s => AddrMode.addr (.rip (π.rel32 code 21)) s ((π.pc code 109) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 109) 6 (.rip (π.rel32 code 21))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b29_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 109)
      [0x48, 0x8B, 0x35, 0x66, 0xB5, 0x00, 0x00] (o_b29_1 place___init_tls)
      rmap%[(2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 110) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 109) (ForAllInputs (DataLoadPre (place___init_tls.pc code 109) (fun s => AddrMode.addr (.rip (place___init_tls.rel32 code 21)) s ((place___init_tls.pc code 109) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (place___init_tls.pc code 109) 6 (.rip (place___init_tls.rel32 code 21)))
      [] [] [.reg 6, .rip] :=
    ((movR64M64Effect_footprint (place___init_tls.pc code 109) 6 (.rip (place___init_tls.rel32 code 21))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x35, 0x66, 0xB5, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place___init_tls.pc code 109) 0x48 (by kernel_decide) 6 (.rip (place___init_tls.rel32 code 21)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place___init_tls.pc code 109) 0x48 (by kernel_decide) 6 (.rip (place___init_tls.rel32 code 21)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 110) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b29_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 110) (movR64M64Effect (π.pc code 110) 0 (.rip (π.rel32 code 22))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 110) (ForAllInputs (DataLoadPre (π.pc code 110) (fun s => AddrMode.addr (.rip (π.rel32 code 22)) s ((π.pc code 110) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 110) 0 (.rip (π.rel32 code 22))) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b29_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 110)
      [0x48, 0x8B, 0x05, 0x77, 0xB5, 0x00, 0x00] (o_b29_2 place___init_tls)
      rmap%[(0, 59), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 111) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___init_tls.pc code 110) (ForAllInputs (DataLoadPre (place___init_tls.pc code 110) (fun s => AddrMode.addr (.rip (place___init_tls.rel32 code 22)) s ((place___init_tls.pc code 110) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (place___init_tls.pc code 110) 0 (.rip (place___init_tls.rel32 code 22)))
      [] [] [.reg 0, .rip] :=
    ((movR64M64Effect_footprint (place___init_tls.pc code 110) 0 (.rip (place___init_tls.rel32 code 22))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x05, 0x77, 0xB5, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place___init_tls.pc code 110) 0x48 (by kernel_decide) 0 (.rip (place___init_tls.rel32 code 22)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place___init_tls.pc code 110) 0x48 (by kernel_decide) 0 (.rip (place___init_tls.rel32 code 22)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 59), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___init_tls.pc code 111) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b29 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .terminate (.br ⟨.local 15, RegMap.args [(0, 59), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)

theorem last_b29 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place___init_tls ctx (ir place___init_tls)) rmap%[(0, 59), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___init_tls.pc code 111)
      [0xE9, 0xE5, 0xFE, 0xFF, 0xFF] (t_b29 place___init_tls) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xE5, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place___init_tls.pc code 111) 0xfffffee5 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___init_tls.pc code 111) 0xfffffee5 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 61) r3 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___init_tls.blockAddr code 15) (by kernel_rfl) (by kernel_decide)

noncomputable def t_b30 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 30)) 55⟩ { target := .local 30, kept := #v[], arity := rfl, guard := none })

end ProvableZdr.Llama2c.Img.Fn.__init_tls
