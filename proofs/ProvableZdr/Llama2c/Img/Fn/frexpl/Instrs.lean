/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.frexpl
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Sections
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.frexpl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def o_b0_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (subR64Imm8Effect (π.pc code 0) 4 0x28) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)

theorem instr_b0_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 0)) (place_frexpl.pc code 0)
      [0x48, 0x83, 0xEC, 0x28] (o_b0_0 place_frexpl)
      rmap%[] (place_frexpl.pc code 1) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_frexpl.pc code 0) (fun s => s.RIP = (place_frexpl.pc code 0)) (subR64Imm8Effect (place_frexpl.pc code 0) 4 0x28)
      [.gpr 4] [] [.reg 4, .flags, .rip] :=
    ((subR64Imm8Effect_footprint (place_frexpl.pc code 0) 4 0x28).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xEC, 0x28]) f0
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step (place_frexpl.pc code 0) 0x48 0xec 0x28 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact (place_frexpl.pc code 0) 0x48 0xec 0x28 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[]) (p' := place_frexpl.pc code 1) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b0 (π : Placement) : Body LinuxUser.KernelData 56 :=
  cutBlock (π.pc code 1)

theorem last_b0 (cm blockCode : CodeMap) :
    InstrLast (n := 56) engineMachine cm blockCode (ReachedV engineMachine cm code place_frexpl ctx (ir place_frexpl)) rmap%[] (place_frexpl.pc code 1)
      [0xDB, 0x6C, 0x24, 0x30] (t_b0 place_frexpl) :=
  InstrLast.cut

noncomputable def t_b1 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 2)

theorem last_b1 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_frexpl ctx (ir place_frexpl)) (entryMap (live 1)) (place_frexpl.pc code 2)
      [0xDD, 0xD8] (t_b1 place_frexpl) :=
  InstrLast.cut

noncomputable def o_b2_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 3) (movzxR32R16Effect (π.pc code 3) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movzxR32R16Effect (π.pc code 3) 3 2 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b2_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 2)) (place_frexpl.pc code 3)
      [0x0F, 0xB7, 0xD2] (o_b2_0 place_frexpl)
      rmap%[(0, 0), (2, 55), (4, 4)] (place_frexpl.pc code 4) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_frexpl.pc code 3) (fun s => s.RIP = (place_frexpl.pc code 3)) (movzxR32R16Effect (place_frexpl.pc code 3) 3 2 2)
      [.gpr 2] [] [.reg 2, .rip] :=
    ((movzxR32R16Effect_footprint (place_frexpl.pc code 3) 3 2 2).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0xB7, 0xD2]) f0
    (fun tsc pf => (StepEffectAt.of_model (movzx_r32_r16_effect_step (place_frexpl.pc code 3) 0xd2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movzx_r32_r16_effect_exact (place_frexpl.pc code 3) 0xd2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 55), (4, 4)]) (p' := place_frexpl.pc code 4) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 4) (andAxImm16Effect (π.pc code 4) 0x8000) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (andAxImm16Effect (π.pc code 4) 0x8000) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b2_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (2, 55), (4, 4)] (place_frexpl.pc code 4)
      [0x66, 0x25, 0x00, 0x80] (o_b2_1 place_frexpl)
      rmap%[(0, 57), (2, 55), (4, 4)] (place_frexpl.pc code 5) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_frexpl.pc code 4) (fun s => s.RIP = (place_frexpl.pc code 4)) (andAxImm16Effect (place_frexpl.pc code 4) 0x8000)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((andAxImm16Effect_footprint (place_frexpl.pc code 4) 0x8000).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x25, 0x00, 0x80]) f1
    (fun tsc pf => (StepEffectAt.of_model (and_ax_imm16_effect_step (place_frexpl.pc code 4) 0x8000) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_ax_imm16_effect_exact (place_frexpl.pc code 4) 0x8000) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (2, 55), (4, 4)]) (p' := place_frexpl.pc code 5) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 60 :=
  .letOp (n := 59) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (subR32Imm32Effect (π.pc code 5) 6 2 0x3ffe) (Reg.operands [.gpr 2] [])) #v[55]
    (.nil)

theorem instr_b2_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (2, 55), (4, 4)] (place_frexpl.pc code 5)
      [0x81, 0xEA, 0xFE, 0x3F, 0x00, 0x00] (o_b2_2 place_frexpl)
      rmap%[(0, 57), (4, 4)] (place_frexpl.pc code 6) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_frexpl.pc code 5) (fun s => s.RIP = (place_frexpl.pc code 5)) (subR32Imm32Effect (place_frexpl.pc code 5) 6 2 0x3ffe)
      [.gpr 2] [] [.reg 2, .flags, .rip] :=
    ((subR32Imm32Effect_footprint (place_frexpl.pc code 5) 6 2 0x3ffe).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x81, 0xEA, 0xFE, 0x3F, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_imm32_effect_step (place_frexpl.pc code 5) 0xea 0x3ffe (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_imm32_effect_exact (place_frexpl.pc code 5) 0xea 0x3ffe (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 59) (InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 57), (4, 4)]) (p' := place_frexpl.pc code 6) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b2_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 6) (orAxImm16Effect (π.pc code 6) 0x3ffe) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (orAxImm16Effect (π.pc code 6) 0x3ffe) (Reg.operands [.gpr 0] [])) #v[57]
    (.nil))

theorem instr_b2_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 57), (4, 4)] (place_frexpl.pc code 6)
      [0x66, 0x0D, 0xFE, 0x3F] (o_b2_3 place_frexpl)
      rmap%[(0, 60), (4, 4)] (place_frexpl.pc code 7) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_frexpl.pc code 6) (fun s => s.RIP = (place_frexpl.pc code 6)) (orAxImm16Effect (place_frexpl.pc code 6) 0x3ffe)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((orAxImm16Effect_footprint (place_frexpl.pc code 6) 0x3ffe).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0D, 0xFE, 0x3F]) f3
    (fun tsc pf => (StepEffectAt.of_model (or_ax_imm16_effect_step (place_frexpl.pc code 6) 0x3ffe) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (or_ax_imm16_effect_exact (place_frexpl.pc code 6) 0x3ffe) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f3 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 60), (4, 4)]) (p' := place_frexpl.pc code 7) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b2_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 63 :=
  .letOp (n := 62) (.exec (π.pc code 7) (ForAllInputs (DataStorePre (π.pc code 7) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 7) + BitVec.ofNat 64 5)) 2)) (movM16R16Effect (π.pc code 7) 5 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[60, 4]
    (.nil)

theorem instr_b2_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 60), (4, 4)] (place_frexpl.pc code 7)
      [0x66, 0x89, 0x44, 0x24, 0x18] (o_b2_4 place_frexpl)
      rmap%[(0, 60), (4, 4)] (place_frexpl.pc code 8) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_frexpl.pc code 7) (ForAllInputs (DataStorePre (place_frexpl.pc code 7) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((place_frexpl.pc code 7) + BitVec.ofNat 64 5)) 2)) (movM16R16Effect (place_frexpl.pc code 7) 5 0 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    ((movM16R16Effect_footprint (place_frexpl.pc code 7) 5 0 (.sib 4 none 0 (.d8 0x18))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x89, 0x44, 0x24, 0x18]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m16_r16_effect_step_data (place_frexpl.pc code 7) 0 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m16_r16_effect_exact_data (place_frexpl.pc code 7) 0 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 62) (InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 60), (4, 4)]) (p' := place_frexpl.pc code 8) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b2 (π : Placement) : Body LinuxUser.KernelData 63 :=
  cutBlock (π.pc code 8)

theorem last_b2 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place_frexpl ctx (ir place_frexpl)) rmap%[(0, 60), (4, 4)] (place_frexpl.pc code 8)
      [0xDB, 0x6C, 0x24, 0x10] (t_b2 place_frexpl) :=
  InstrLast.cut

noncomputable def o_b3_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 9) (addR64Imm8Effect (π.pc code 9) 4 0x28) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (addR64Imm8Effect (π.pc code 9) 4 0x28) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b3_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 3)) (place_frexpl.pc code 9)
      [0x48, 0x83, 0xC4, 0x28] (o_b3_0 place_frexpl)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place_frexpl.pc code 10) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_frexpl.pc code 9) (fun s => s.RIP = (place_frexpl.pc code 9)) (addR64Imm8Effect (place_frexpl.pc code 9) 4 0x28)
      [.gpr 4] [] [.reg 4, .flags, .rip] :=
    ((addR64Imm8Effect_footprint (place_frexpl.pc code 9) 4 0x28).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xC4, 0x28]) f0
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step (place_frexpl.pc code 9) 0x48 0xc4 0x28 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact (place_frexpl.pc code 9) 0x48 0xc4 0x28 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_frexpl.pc code 10) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b3 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 10) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 10) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 10) (ForAllInputs (DataRetPre (π.pc code 10))) (retEffect) (Reg.operands [.gpr 4] [])) #v[55]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))

theorem last_b3 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_frexpl ctx (ir place_frexpl)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place_frexpl.pc code 10)
      [0xC3] (t_b3 place_frexpl) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_frexpl.pc code 10) (ForAllInputs (DataRetPre (place_frexpl.pc code 10))) (retEffect)
      [.gpr 4] [] [.reg 4, .rip] :=
    ((retEffect_footprint (place_frexpl.pc code 10)).facts (ForAllInputs.of_stateOf (DataRetPre.of_stateOf (by lift_reads))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC3]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (ret_effect_step_data (place_frexpl.pc code 10))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (ret_effect_exact_data (place_frexpl.pc code 10))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.target) trivial (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 58) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact VM.InstrLastInside.ret (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) f1 r1 (by kernel_decide) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b4 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 11)

theorem last_b4 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_frexpl ctx (ir place_frexpl)) (entryMap (live 4)) (place_frexpl.pc code 11)
      [0xD9, 0xEE] (t_b4 place_frexpl) :=
  InstrLast.cut

noncomputable def t_b5 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.pure (condOp 5)) #v[19]
    (.terminate (.condBr (Fin.last 55) ⟨.local 8, RegMap.args (entryMap (live 5)) 56⟩ ⟨.local 6, RegMap.args (entryMap (live 5)) 56⟩))

theorem last_b5 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_frexpl ctx (ir place_frexpl)) (entryMap (live 5)) (place_frexpl.pc code 12)
      [0x75, 0x0C] (t_b5 place_frexpl) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x0C])
    (fun _ => (jcc_rel8_effect_step (place_frexpl.pc code 12) 5 0xc))
    (fun _ => (jcc_rel8_effect_exact (place_frexpl.pc code 12) 5 0xc))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 55) r0 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_frexpl.blockAddr code 8) (fall := place_frexpl.blockAddr code 6) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b6 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.exec (π.pc code 13) (ForAllInputs (DataStorePre (π.pc code 13) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 13) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 13) 6 (.base 7 .none) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.terminate (.br ⟨.local 7, RegMap.args [(7, 7)] 56⟩))

theorem last_b6 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_frexpl ctx (ir place_frexpl)) (entryMap (live 6)) (place_frexpl.pc code 13)
      [0xC7, 0x07, 0x00, 0x00, 0x00, 0x00] (t_b6 place_frexpl) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_frexpl.pc code 13) (ForAllInputs (DataStorePre (place_frexpl.pc code 13) (fun s => AddrMode.addr (.base 7 .none) s ((place_frexpl.pc code 13) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (place_frexpl.pc code 13) 6 (.base 7 .none) 0x0)
      [.gpr 7] [] [.rip] :=
    ((movM32Imm32Effect_footprint (place_frexpl.pc code 13) 6 (.base 7 .none) 0x0).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xC7, 0x07, 0x00, 0x00, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data (place_frexpl.pc code 13) (.base 7 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_imm32_effect_exact_data (place_frexpl.pc code 13) (.base 7 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrLast.ofInside (n := 55) (InstrLastInside.exec (n := 55) (ρ' := rmap%[(7, 7)]) (p' := (place_frexpl.pc code 14)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 56) (by kernel_rfl) (by kernel_decide)))

noncomputable def t_b7 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 14)

theorem last_b7 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_frexpl ctx (ir place_frexpl)) (entryMap (live 7)) (place_frexpl.pc code 14)
      [0xDB, 0x6C, 0x24, 0x30] (t_b7 place_frexpl) :=
  InstrLast.cut

noncomputable def t_b8 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 15)

theorem last_b8 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_frexpl ctx (ir place_frexpl)) (entryMap (live 8)) (place_frexpl.pc code 15)
      [0xDB, 0x6C, 0x24, 0x30] (t_b8 place_frexpl) :=
  InstrLast.cut

noncomputable def o_b9_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 16) (movR64M64Effect (π.pc code 16) 7 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 16) (ForAllInputs (DataLoadPre (π.pc code 16) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 16) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 16) 7 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b9_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 9)) (place_frexpl.pc code 16)
      [0x48, 0x8B, 0x7C, 0x24, 0x18] (o_b9_0 place_frexpl)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place_frexpl.pc code 17) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_frexpl.pc code 16) (ForAllInputs (DataLoadPre (place_frexpl.pc code 16) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((place_frexpl.pc code 16) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (place_frexpl.pc code 16) 7 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 4] [] [.reg 7, .rip] :=
    ((movR64M64Effect_footprint (place_frexpl.pc code 16) 7 (.sib 4 none 0 (.d8 0x18))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x7C, 0x24, 0x18]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_frexpl.pc code 16) 0x48 (by kernel_decide) 7 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_frexpl.pc code 16) 0x48 (by kernel_decide) 7 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_frexpl.pc code 17) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 17) (ForAllInputs (DataRmwPre (π.pc code 17) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 17) + BitVec.ofNat 64 3)) 4)) (subMImm8Effect (π.pc code 17) 3 32 (.base 7 .none) 0x78) (Reg.operands [.gpr 7] [])) #v[55]
    (.nil)

theorem instr_b9_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place_frexpl.pc code 17)
      [0x83, 0x2F, 0x78] (o_b9_1 place_frexpl)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place_frexpl.pc code 18) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_frexpl.pc code 17) (ForAllInputs (DataRmwPre (place_frexpl.pc code 17) (fun s => AddrMode.addr (.base 7 .none) s ((place_frexpl.pc code 17) + BitVec.ofNat 64 3)) 4)) (subMImm8Effect (place_frexpl.pc code 17) 3 32 (.base 7 .none) 0x78)
      [.gpr 7] [] [.flags, .rip] :=
    ((subMImm8Effect32_footprint (place_frexpl.pc code 17) 3 (.base 7 .none) 0x78).facts (ForAllInputs.of_stateOf (DataRmwPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0x2F, 0x78]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (sub_m32_imm8_effect_step_data (place_frexpl.pc code 17) (.base 7 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x78)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (sub_m32_imm8_effect_exact_data (place_frexpl.pc code 17) (.base 7 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x78)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_frexpl.pc code 18) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b9_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 61 :=
  .letOp (n := 58) (.out (π.pc code 18) (popR64Effect (π.pc code 18) 1 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 59) (.out (π.pc code 18) (popR64Effect (π.pc code 18) 1 0) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 18) (ForAllInputs (DataPopPre (π.pc code 18))) (popR64Effect (π.pc code 18) 1 0) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)))

theorem instr_b9_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place_frexpl.pc code 18)
      [0x58] (o_b9_2 place_frexpl)
      rmap%[(0, 58), (1, 1), (3, 3), (4, 59), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place_frexpl.pc code 19) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_frexpl.pc code 18) (ForAllInputs (DataPopPre (place_frexpl.pc code 18))) (popR64Effect (place_frexpl.pc code 18) 1 0)
      [.gpr 4] [] [.reg 0, .reg 4, .rip] :=
    ((popR64Effect_footprint (place_frexpl.pc code 18) 1 0).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x58]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data (place_frexpl.pc code 18) 0x58 (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data (place_frexpl.pc code 18) 0x58 (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 59) f2 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 58), (1, 1), (3, 3), (4, 59), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_frexpl.pc code 19) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 64 :=
  .letOp (n := 61) (.out (π.pc code 19) (popR64Effect (π.pc code 19) 1 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[59]
    (.letOp (n := 62) (.out (π.pc code 19) (popR64Effect (π.pc code 19) 1 2) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 19) (ForAllInputs (DataPopPre (π.pc code 19))) (popR64Effect (π.pc code 19) 1 2) (Reg.operands [.gpr 4] [])) #v[59]
    (.nil)))

theorem instr_b9_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 58), (1, 1), (3, 3), (4, 59), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place_frexpl.pc code 19)
      [0x5A] (o_b9_3 place_frexpl)
      rmap%[(0, 58), (1, 1), (2, 61), (3, 3), (4, 62), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place_frexpl.pc code 20) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_frexpl.pc code 19) (ForAllInputs (DataPopPre (place_frexpl.pc code 19))) (popR64Effect (place_frexpl.pc code 19) 1 2)
      [.gpr 4] [] [.reg 2, .reg 4, .rip] :=
    ((popR64Effect_footprint (place_frexpl.pc code 19) 1 2).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x5A]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data (place_frexpl.pc code 19) 0x5a (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data (place_frexpl.pc code 19) 0x5a (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 62) f3 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 58), (1, 1), (2, 61), (3, 3), (4, 62), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_frexpl.pc code 20) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b9 (_π : Placement) : Body LinuxUser.KernelData 64 :=
  .terminate (.br ⟨.local 3, RegMap.args [(0, 58), (1, 1), (2, 61), (3, 3), (4, 62), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩)

theorem last_b9 (cm blockCode : CodeMap) :
    InstrLast (n := 64) engineMachine cm blockCode (ReachedV engineMachine cm code place_frexpl ctx (ir place_frexpl)) rmap%[(0, 58), (1, 1), (2, 61), (3, 3), (4, 62), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place_frexpl.pc code 20)
      [0xEB, 0xBC] (t_b9 place_frexpl) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0xBC])
    (fun hl => (jmp_rel8_effect_step_data (place_frexpl.pc code 20) 0xbc (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place_frexpl.pc code 20) 0xbc (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 64) r4 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_frexpl.blockAddr code 3) (by kernel_rfl) (by kernel_decide)

noncomputable def instrs_b0 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 0)) (π.pc code 0) [0x48, 0x83, 0xEC, 0x28] (o_b0_0 π)
    (.last rmap%[] (π.pc code 1) [0xDB, 0x6C, 0x24, 0x30] 0 (t_b0 π))

theorem instrs_b0_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_frexpl ctx (ir place_frexpl)) blockCode (instrs_b0 place_frexpl) :=
  .cons (instr_b0_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b0 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b0 : ∀ x ∈ codeRange (place_frexpl.blockAddr code 0) (instrs_b0 place_frexpl).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xd9db 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_frexpl ctx (ir place_frexpl) 0 (b0 place_frexpl) (instrs_b0 place_frexpl) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b0_lockstep cm _, fun x hx => hcode x (code_b0 x hx)⟩

noncomputable def instrs_b1 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 1)) (π.pc code 2) [0xDD, 0xD8] 0 (t_b1 π)

theorem instrs_b1_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_frexpl ctx (ir place_frexpl)) blockCode (instrs_b1 place_frexpl) :=
  .last (last_b1 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b1 : ∀ x ∈ codeRange (place_frexpl.blockAddr code 1) (instrs_b1 place_frexpl).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xd9f7 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_frexpl ctx (ir place_frexpl) 1 (b1 place_frexpl) (instrs_b1 place_frexpl) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b1_lockstep cm _, fun x hx => hcode x (code_b1 x hx)⟩

noncomputable def instrs_b2 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 2)) (π.pc code 3) [0x0F, 0xB7, 0xD2] (o_b2_0 π)
    (.cons rmap%[(0, 0), (2, 55), (4, 4)] (π.pc code 4) [0x66, 0x25, 0x00, 0x80] (o_b2_1 π)
    (.cons rmap%[(0, 57), (2, 55), (4, 4)] (π.pc code 5) [0x81, 0xEA, 0xFE, 0x3F, 0x00, 0x00] (o_b2_2 π)
    (.cons rmap%[(0, 57), (4, 4)] (π.pc code 6) [0x66, 0x0D, 0xFE, 0x3F] (o_b2_3 π)
    (.cons rmap%[(0, 60), (4, 4)] (π.pc code 7) [0x66, 0x89, 0x44, 0x24, 0x18] (o_b2_4 π)
    (.last rmap%[(0, 60), (4, 4)] (π.pc code 8) [0xDB, 0x6C, 0x24, 0x10] 0 (t_b2 π))))))

theorem instrs_b2_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_frexpl ctx (ir place_frexpl)) blockCode (instrs_b2 place_frexpl) :=
  .cons (instr_b2_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b2_4 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b2 cm blockCode) (List.cons_ne_nil _ _))))))

theorem code_b2 : ∀ x ∈ codeRange (place_frexpl.blockAddr code 2) (instrs_b2 place_frexpl).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xda00 26 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_frexpl ctx (ir place_frexpl) 2 (b2 place_frexpl) (instrs_b2 place_frexpl) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b2_lockstep cm _, fun x hx => hcode x (code_b2 x hx)⟩

noncomputable def instrs_b3 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 3)) (π.pc code 9) [0x48, 0x83, 0xC4, 0x28] (o_b3_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 10) [0xC3] 1 (t_b3 π))

theorem instrs_b3_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_frexpl ctx (ir place_frexpl)) blockCode (instrs_b3 place_frexpl) :=
  .cons (instr_b3_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b3 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b3 : ∀ x ∈ codeRange (place_frexpl.blockAddr code 3) (instrs_b3 place_frexpl).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xda1c 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_frexpl ctx (ir place_frexpl) 3 (b3 place_frexpl) (instrs_b3 place_frexpl) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b3_lockstep cm _, fun x hx => hcode x (code_b3 x hx)⟩

noncomputable def instrs_b4 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 4)) (π.pc code 11) [0xD9, 0xEE] 0 (t_b4 π)

theorem instrs_b4_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_frexpl ctx (ir place_frexpl)) blockCode (instrs_b4 place_frexpl) :=
  .last (last_b4 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b4 : ∀ x ∈ codeRange (place_frexpl.blockAddr code 4) (instrs_b4 place_frexpl).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xda21 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_frexpl ctx (ir place_frexpl) 4 (b4 place_frexpl) (instrs_b4 place_frexpl) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b4_lockstep cm _, fun x hx => hcode x (code_b4 x hx)⟩

noncomputable def instrs_b5 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 5)) (π.pc code 12) [0x75, 0x0C] 1 (t_b5 π)

theorem instrs_b5_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_frexpl ctx (ir place_frexpl)) blockCode (instrs_b5 place_frexpl) :=
  .last (last_b5 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b5 : ∀ x ∈ codeRange (place_frexpl.blockAddr code 5) (instrs_b5 place_frexpl).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xda2b 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_frexpl ctx (ir place_frexpl) 5 (b5 place_frexpl) (instrs_b5 place_frexpl) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b5_lockstep cm _, fun x hx => hcode x (code_b5 x hx)⟩

noncomputable def instrs_b6 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 6)) (π.pc code 13) [0xC7, 0x07, 0x00, 0x00, 0x00, 0x00] 1 (t_b6 π)

theorem instrs_b6_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_frexpl ctx (ir place_frexpl)) blockCode (instrs_b6 place_frexpl) :=
  .last (last_b6 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b6 : ∀ x ∈ codeRange (place_frexpl.blockAddr code 6) (instrs_b6 place_frexpl).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xda2d 6 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b6 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_frexpl ctx (ir place_frexpl) 6 (b6 place_frexpl) (instrs_b6 place_frexpl) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b6_lockstep cm _, fun x hx => hcode x (code_b6 x hx)⟩

noncomputable def instrs_b7 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 7)) (π.pc code 14) [0xDB, 0x6C, 0x24, 0x30] 0 (t_b7 π)

theorem instrs_b7_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_frexpl ctx (ir place_frexpl)) blockCode (instrs_b7 place_frexpl) :=
  .last (last_b7 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b7 : ∀ x ∈ codeRange (place_frexpl.blockAddr code 7) (instrs_b7 place_frexpl).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xda33 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b7 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_frexpl ctx (ir place_frexpl) 7 (b7 place_frexpl) (instrs_b7 place_frexpl) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b7_lockstep cm _, fun x hx => hcode x (code_b7 x hx)⟩

noncomputable def instrs_b8 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 8)) (π.pc code 15) [0xDB, 0x6C, 0x24, 0x30] 0 (t_b8 π)

theorem instrs_b8_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_frexpl ctx (ir place_frexpl)) blockCode (instrs_b8 place_frexpl) :=
  .last (last_b8 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b8 : ∀ x ∈ codeRange (place_frexpl.blockAddr code 8) (instrs_b8 place_frexpl).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xda39 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b8 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_frexpl ctx (ir place_frexpl) 8 (b8 place_frexpl) (instrs_b8 place_frexpl) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b8_lockstep cm _, fun x hx => hcode x (code_b8 x hx)⟩

noncomputable def instrs_b9 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 9)) (π.pc code 16) [0x48, 0x8B, 0x7C, 0x24, 0x18] (o_b9_0 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 17) [0x83, 0x2F, 0x78] (o_b9_1 π)
    (.cons rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 18) [0x58] (o_b9_2 π)
    (.cons rmap%[(0, 58), (1, 1), (3, 3), (4, 59), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 19) [0x5A] (o_b9_3 π)
    (.last rmap%[(0, 58), (1, 1), (2, 61), (3, 3), (4, 62), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 20) [0xEB, 0xBC] 1 (t_b9 π)))))

theorem instrs_b9_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_frexpl ctx (ir place_frexpl)) blockCode (instrs_b9 place_frexpl) :=
  .cons (instr_b9_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b9_3 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b9 cm blockCode) (List.cons_ne_nil _ _)))))

theorem code_b9 : ∀ x ∈ codeRange (place_frexpl.blockAddr code 9) (instrs_b9 place_frexpl).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xda54 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b9 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_frexpl ctx (ir place_frexpl) 9 (b9 place_frexpl) (instrs_b9 place_frexpl) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b9_lockstep cm _, fun x hx => hcode x (code_b9 x hx)⟩

noncomputable def instrs_from9 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  [instrs_b9 place_frexpl]

theorem blocks_from9 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_frexpl ctx (ir place_frexpl) 9 instrs_from9 :=
  .cons (by kernel_rfl) (block_b9 cm hcode) (.nil (blocks_past place_frexpl))

noncomputable def instrs_from8 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b8 place_frexpl :: instrs_from9

theorem blocks_from8 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_frexpl ctx (ir place_frexpl) 8 instrs_from8 :=
  .cons (by kernel_rfl) (block_b8 cm hcode) (blocks_from9 cm hcode)

noncomputable def instrs_from7 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b7 place_frexpl :: instrs_from8

theorem blocks_from7 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_frexpl ctx (ir place_frexpl) 7 instrs_from7 :=
  .cons (by kernel_rfl) (block_b7 cm hcode) (blocks_from8 cm hcode)

noncomputable def instrs_from6 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b6 place_frexpl :: instrs_from7

theorem blocks_from6 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_frexpl ctx (ir place_frexpl) 6 instrs_from6 :=
  .cons (by kernel_rfl) (block_b6 cm hcode) (blocks_from7 cm hcode)

noncomputable def instrs_from5 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b5 place_frexpl :: instrs_from6

theorem blocks_from5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_frexpl ctx (ir place_frexpl) 5 instrs_from5 :=
  .cons (by kernel_rfl) (block_b5 cm hcode) (blocks_from6 cm hcode)

noncomputable def instrs_from4 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b4 place_frexpl :: instrs_from5

theorem blocks_from4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_frexpl ctx (ir place_frexpl) 4 instrs_from4 :=
  .cons (by kernel_rfl) (block_b4 cm hcode) (blocks_from5 cm hcode)

noncomputable def instrs_from3 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b3 place_frexpl :: instrs_from4

theorem blocks_from3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_frexpl ctx (ir place_frexpl) 3 instrs_from3 :=
  .cons (by kernel_rfl) (block_b3 cm hcode) (blocks_from4 cm hcode)

noncomputable def instrs_from2 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b2 place_frexpl :: instrs_from3

theorem blocks_from2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_frexpl ctx (ir place_frexpl) 2 instrs_from2 :=
  .cons (by kernel_rfl) (block_b2 cm hcode) (blocks_from3 cm hcode)

noncomputable def instrs_from1 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b1 place_frexpl :: instrs_from2

theorem blocks_from1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_frexpl ctx (ir place_frexpl) 1 instrs_from1 :=
  .cons (by kernel_rfl) (block_b1 cm hcode) (blocks_from2 cm hcode)

noncomputable def instrs_from0 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b0 place_frexpl :: instrs_from1

theorem blocks_from0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_frexpl ctx (ir place_frexpl) 0 instrs_from0 :=
  .cons (by kernel_rfl) (block_b0 cm hcode) (blocks_from1 cm hcode)

noncomputable def funcInstrs (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs engineMachine cm code place_frexpl ctx (ir place_frexpl) :=
  .ofBlocks (blocks_from0 cm hcode) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.frexpl
