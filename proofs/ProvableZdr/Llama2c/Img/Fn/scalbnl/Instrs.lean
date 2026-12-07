/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.scalbnl
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Sections
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.scalbnl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def t_b0 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 0)

theorem last_b0 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_scalbnl ctx (ir place_scalbnl)) (entryMap (live 0)) (place_scalbnl.pc code 0)
      [0xDB, 0x6C, 0x24, 0x08] (t_b0 place_scalbnl) :=
  InstrLast.cut

noncomputable def o_b1_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (leaR32Effect (π.pc code 1) 6 0 (.base 7 (.d32 0xffffc001))) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil)

theorem instr_b1_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 1)) (place_scalbnl.pc code 1)
      [0x8D, 0x87, 0x01, 0xC0, 0xFF, 0xFF] (o_b1_0 place_scalbnl)
      rmap%[(7, 7)] (place_scalbnl.pc code 2) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_scalbnl.pc code 1) (fun s => s.RIP = (place_scalbnl.pc code 1)) (leaR32Effect (place_scalbnl.pc code 1) 6 0 (.base 7 (.d32 0xffffc001)))
      [.gpr 7] [] [.reg 0, .rip] :=
    ((leaR32Effect_footprint (place_scalbnl.pc code 1) 6 0 (.base 7 (.d32 0xffffc001))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8D, 0x87, 0x01, 0xC0, 0xFF, 0xFF]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_effect_step (place_scalbnl.pc code 1) 0 (.base 7 (.d32 0xffffc001)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_effect_exact (place_scalbnl.pc code 1) 0 (.base 7 (.d32 0xffffc001)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(7, 7)]) (p' := place_scalbnl.pc code 2) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b1 (π : Placement) : Body LinuxUser.KernelData 56 :=
  cutBlock (π.pc code 2)

theorem last_b1 (cm blockCode : CodeMap) :
    InstrLast (n := 56) engineMachine cm blockCode (ReachedV engineMachine cm code place_scalbnl ctx (ir place_scalbnl)) rmap%[(7, 7)] (place_scalbnl.pc code 2)
      [0xDB, 0x2D, 0x1D, 0x4C, 0x00, 0x00] (t_b1 place_scalbnl) :=
  InstrLast.cut

noncomputable def o_b2_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (leaR32Effect (π.pc code 3) 6 0 (.base 7 (.d32 0xffff8002))) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil)

theorem instr_b2_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 2)) (place_scalbnl.pc code 3)
      [0x8D, 0x87, 0x02, 0x80, 0xFF, 0xFF] (o_b2_0 place_scalbnl)
      rmap%[(7, 7)] (place_scalbnl.pc code 4) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_scalbnl.pc code 3) (fun s => s.RIP = (place_scalbnl.pc code 3)) (leaR32Effect (place_scalbnl.pc code 3) 6 0 (.base 7 (.d32 0xffff8002)))
      [.gpr 7] [] [.reg 0, .rip] :=
    ((leaR32Effect_footprint (place_scalbnl.pc code 3) 6 0 (.base 7 (.d32 0xffff8002))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8D, 0x87, 0x02, 0x80, 0xFF, 0xFF]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_effect_step (place_scalbnl.pc code 3) 0 (.base 7 (.d32 0xffff8002)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_effect_exact (place_scalbnl.pc code 3) 0 (.base 7 (.d32 0xffff8002)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(7, 7)]) (p' := place_scalbnl.pc code 4) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b2 (π : Placement) : Body LinuxUser.KernelData 56 :=
  cutBlock (π.pc code 4)

theorem last_b2 (cm blockCode : CodeMap) :
    InstrLast (n := 56) engineMachine cm blockCode (ReachedV engineMachine cm code place_scalbnl ctx (ir place_scalbnl)) rmap%[(7, 7)] (place_scalbnl.pc code 4)
      [0xDE, 0xC9] (t_b2 place_scalbnl) :=
  InstrLast.cut

noncomputable def t_b3 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 5)

theorem last_b3 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_scalbnl ctx (ir place_scalbnl)) (entryMap (live 3)) (place_scalbnl.pc code 5)
      [0xDD, 0xD8] (t_b3 place_scalbnl) :=
  InstrLast.cut

noncomputable def t_b4 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 6)

theorem last_b4 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_scalbnl ctx (ir place_scalbnl)) (entryMap (live 4)) (place_scalbnl.pc code 6)
      [0xDD, 0xD8] (t_b4 place_scalbnl) :=
  InstrLast.cut

noncomputable def t_b5 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 7)

theorem last_b5 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_scalbnl ctx (ir place_scalbnl)) (entryMap (live 5)) (place_scalbnl.pc code 7)
      [0xD9, 0xE8] (t_b5 place_scalbnl) :=
  InstrLast.cut

noncomputable def o_b6_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR32R32Effect (π.pc code 8) 2 0 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil)

theorem instr_b6_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 6)) (place_scalbnl.pc code 8)
      [0x89, 0xF8] (o_b6_0 place_scalbnl)
      rmap%[(7, 7)] (place_scalbnl.pc code 9) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_scalbnl.pc code 8) (fun s => s.RIP = (place_scalbnl.pc code 8)) (movR32R32Effect (place_scalbnl.pc code 8) 2 0 7)
      [.gpr 7] [] [.reg 0, .rip] :=
    ((movR32R32Effect_footprint (place_scalbnl.pc code 8) 2 0 7).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xF8]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place_scalbnl.pc code 8) 0xf8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place_scalbnl.pc code 8) 0xf8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(7, 7)]) (p' := place_scalbnl.pc code 9) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b6_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 59 :=
  .letOp (n := 56) (.out (π.pc code 9) (cmpR32Imm32Effect (π.pc code 9) 6 7 0xffffc002) (EffectPart.reads (.flag .SF) [.gpr 7] []) (.flag .SF)) #v[7]
    (.letOp (n := 57) (.out (π.pc code 9) (cmpR32Imm32Effect (π.pc code 9) 6 7 0xffffc002) (EffectPart.reads (.flag .OF) [.gpr 7] []) (.flag .OF)) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (cmpR32Imm32Effect (π.pc code 9) 6 7 0xffffc002) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil)))

theorem instr_b6_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(7, 7)] (place_scalbnl.pc code 9)
      [0x81, 0xFF, 0x02, 0xC0, 0xFF, 0xFF] (o_b6_1 place_scalbnl)
      rmap%[(7, 7), (20, 56), (21, 57)] (place_scalbnl.pc code 10) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_scalbnl.pc code 9) (fun s => s.RIP = (place_scalbnl.pc code 9)) (cmpR32Imm32Effect (place_scalbnl.pc code 9) 6 7 0xffffc002)
      [.gpr 7] [] [.flags, .rip] :=
    ((cmpR32Imm32Effect_footprint (place_scalbnl.pc code 9) 6 7 0xffffc002).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x81, 0xFF, 0x02, 0xC0, 0xFF, 0xFF]) f1
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm32_effect_step (place_scalbnl.pc code 9) 0xff 0xffffc002 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm32_effect_exact (place_scalbnl.pc code 9) 0xff 0xffffc002 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 57) f1 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(7, 7), (20, 56), (21, 57)]) (p' := place_scalbnl.pc code 10) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b6 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 13)) #v[56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 5, RegMap.args [(7, 7), (20, 56), (21, 57)] 60⟩ ⟨.local 7, RegMap.args [(7, 7), (20, 56), (21, 57)] 60⟩))

theorem last_b6 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_scalbnl ctx (ir place_scalbnl)) rmap%[(7, 7), (20, 56), (21, 57)] (place_scalbnl.pc code 10)
      [0x7D, 0xE0] (t_b6 place_scalbnl) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x7D, 0xE0])
    (fun _ => (jcc_rel8_effect_step (place_scalbnl.pc code 10) 13 0xe0))
    (fun _ => (jcc_rel8_effect_exact (place_scalbnl.pc code 10) 13 0xe0))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_scalbnl.blockAddr code 5) (fall := place_scalbnl.blockAddr code 7) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b7 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 11)

theorem last_b7 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_scalbnl ctx (ir place_scalbnl)) (entryMap (live 7)) (place_scalbnl.pc code 11)
      [0xDB, 0x2D, 0xE4, 0x4B, 0x00, 0x00] (t_b7 place_scalbnl) :=
  InstrLast.cut

noncomputable def o_b8_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (leaR32Effect (π.pc code 12) 6 0 (.base 7 (.d32 0x7f1a))) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil)

theorem instr_b8_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 8)) (place_scalbnl.pc code 12)
      [0x8D, 0x87, 0x1A, 0x7F, 0x00, 0x00] (o_b8_0 place_scalbnl)
      rmap%[(7, 7)] (place_scalbnl.pc code 13) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_scalbnl.pc code 12) (fun s => s.RIP = (place_scalbnl.pc code 12)) (leaR32Effect (place_scalbnl.pc code 12) 6 0 (.base 7 (.d32 0x7f1a)))
      [.gpr 7] [] [.reg 0, .rip] :=
    ((leaR32Effect_footprint (place_scalbnl.pc code 12) 6 0 (.base 7 (.d32 0x7f1a))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8D, 0x87, 0x1A, 0x7F, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_effect_step (place_scalbnl.pc code 12) 0 (.base 7 (.d32 0x7f1a)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_effect_exact (place_scalbnl.pc code 12) 0 (.base 7 (.d32 0x7f1a)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(7, 7)]) (p' := place_scalbnl.pc code 13) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b8 (π : Placement) : Body LinuxUser.KernelData 56 :=
  cutBlock (π.pc code 13)

theorem last_b8 (cm blockCode : CodeMap) :
    InstrLast (n := 56) engineMachine cm blockCode (ReachedV engineMachine cm code place_scalbnl ctx (ir place_scalbnl)) rmap%[(7, 7)] (place_scalbnl.pc code 13)
      [0xDE, 0xC9] (t_b8 place_scalbnl) :=
  InstrLast.cut

noncomputable def instrs_b0 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 0)) (π.pc code 0) [0xDB, 0x6C, 0x24, 0x08] 0 (t_b0 π)

theorem instrs_b0_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scalbnl ctx (ir place_scalbnl)) blockCode (instrs_b0 place_scalbnl) :=
  .last (last_b0 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b0 : ∀ x ∈ codeRange (place_scalbnl.blockAddr code 0) (instrs_b0 place_scalbnl).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xdaeb 4 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scalbnl ctx (ir place_scalbnl) 0 (b0 place_scalbnl) (instrs_b0 place_scalbnl) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b0_lockstep cm _, fun x hx => hcode x (code_b0 x hx)⟩

noncomputable def instrs_b1 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 1)) (π.pc code 1) [0x8D, 0x87, 0x01, 0xC0, 0xFF, 0xFF] (o_b1_0 π)
    (.last rmap%[(7, 7)] (π.pc code 2) [0xDB, 0x2D, 0x1D, 0x4C, 0x00, 0x00] 0 (t_b1 π))

theorem instrs_b1_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scalbnl ctx (ir place_scalbnl)) blockCode (instrs_b1 place_scalbnl) :=
  .cons (instr_b1_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b1 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b1 : ∀ x ∈ codeRange (place_scalbnl.blockAddr code 1) (instrs_b1 place_scalbnl).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xdaf7 12 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scalbnl ctx (ir place_scalbnl) 1 (b1 place_scalbnl) (instrs_b1 place_scalbnl) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b1_lockstep cm _, fun x hx => hcode x (code_b1 x hx)⟩

noncomputable def instrs_b2 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 2)) (π.pc code 3) [0x8D, 0x87, 0x02, 0x80, 0xFF, 0xFF] (o_b2_0 π)
    (.last rmap%[(7, 7)] (π.pc code 4) [0xDE, 0xC9] 0 (t_b2 π))

theorem instrs_b2_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scalbnl ctx (ir place_scalbnl)) blockCode (instrs_b2 place_scalbnl) :=
  .cons (instr_b2_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b2 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b2 : ∀ x ∈ codeRange (place_scalbnl.blockAddr code 2) (instrs_b2 place_scalbnl).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xdb0c 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scalbnl ctx (ir place_scalbnl) 2 (b2 place_scalbnl) (instrs_b2 place_scalbnl) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b2_lockstep cm _, fun x hx => hcode x (code_b2 x hx)⟩

noncomputable def instrs_b3 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 3)) (π.pc code 5) [0xDD, 0xD8] 0 (t_b3 π)

theorem instrs_b3_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scalbnl ctx (ir place_scalbnl)) blockCode (instrs_b3 place_scalbnl) :=
  .last (last_b3 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b3 : ∀ x ∈ codeRange (place_scalbnl.blockAddr code 3) (instrs_b3 place_scalbnl).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xdb20 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scalbnl ctx (ir place_scalbnl) 3 (b3 place_scalbnl) (instrs_b3 place_scalbnl) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b3_lockstep cm _, fun x hx => hcode x (code_b3 x hx)⟩

noncomputable def instrs_b4 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 4)) (π.pc code 6) [0xDD, 0xD8] 0 (t_b4 π)

theorem instrs_b4_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scalbnl ctx (ir place_scalbnl)) blockCode (instrs_b4 place_scalbnl) :=
  .last (last_b4 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b4 : ∀ x ∈ codeRange (place_scalbnl.blockAddr code 4) (instrs_b4 place_scalbnl).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xdb24 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scalbnl ctx (ir place_scalbnl) 4 (b4 place_scalbnl) (instrs_b4 place_scalbnl) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b4_lockstep cm _, fun x hx => hcode x (code_b4 x hx)⟩

noncomputable def instrs_b5 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 5)) (π.pc code 7) [0xD9, 0xE8] 0 (t_b5 π)

theorem instrs_b5_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scalbnl ctx (ir place_scalbnl)) blockCode (instrs_b5 place_scalbnl) :=
  .last (last_b5 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b5 : ∀ x ∈ codeRange (place_scalbnl.blockAddr code 5) (instrs_b5 place_scalbnl).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xdb26 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scalbnl ctx (ir place_scalbnl) 5 (b5 place_scalbnl) (instrs_b5 place_scalbnl) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b5_lockstep cm _, fun x hx => hcode x (code_b5 x hx)⟩

noncomputable def instrs_b6 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 6)) (π.pc code 8) [0x89, 0xF8] (o_b6_0 π)
    (.cons rmap%[(7, 7)] (π.pc code 9) [0x81, 0xFF, 0x02, 0xC0, 0xFF, 0xFF] (o_b6_1 π)
    (.last rmap%[(7, 7), (20, 56), (21, 57)] (π.pc code 10) [0x7D, 0xE0] 1 (t_b6 π)))

theorem instrs_b6_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scalbnl ctx (ir place_scalbnl)) blockCode (instrs_b6 place_scalbnl) :=
  .cons (instr_b6_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b6_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b6 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b6 : ∀ x ∈ codeRange (place_scalbnl.blockAddr code 6) (instrs_b6 place_scalbnl).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xdb3c 10 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b6 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scalbnl ctx (ir place_scalbnl) 6 (b6 place_scalbnl) (instrs_b6 place_scalbnl) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b6_lockstep cm _, fun x hx => hcode x (code_b6 x hx)⟩

noncomputable def instrs_b7 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 7)) (π.pc code 11) [0xDB, 0x2D, 0xE4, 0x4B, 0x00, 0x00] 0 (t_b7 π)

theorem instrs_b7_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scalbnl ctx (ir place_scalbnl)) blockCode (instrs_b7 place_scalbnl) :=
  .last (last_b7 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b7 : ∀ x ∈ codeRange (place_scalbnl.blockAddr code 7) (instrs_b7 place_scalbnl).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xdb46 6 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b7 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scalbnl ctx (ir place_scalbnl) 7 (b7 place_scalbnl) (instrs_b7 place_scalbnl) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b7_lockstep cm _, fun x hx => hcode x (code_b7 x hx)⟩

noncomputable def instrs_b8 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 8)) (π.pc code 12) [0x8D, 0x87, 0x1A, 0x7F, 0x00, 0x00] (o_b8_0 π)
    (.last rmap%[(7, 7)] (π.pc code 13) [0xDE, 0xC9] 0 (t_b8 π))

theorem instrs_b8_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_scalbnl ctx (ir place_scalbnl)) blockCode (instrs_b8 place_scalbnl) :=
  .cons (instr_b8_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b8 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b8 : ∀ x ∈ codeRange (place_scalbnl.blockAddr code 8) (instrs_b8 place_scalbnl).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xdb5a 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b8 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_scalbnl ctx (ir place_scalbnl) 8 (b8 place_scalbnl) (instrs_b8 place_scalbnl) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b8_lockstep cm _, fun x hx => hcode x (code_b8 x hx)⟩

noncomputable def instrs_from8 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  [instrs_b8 place_scalbnl]

theorem blocks_from8 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scalbnl ctx (ir place_scalbnl) 8 instrs_from8 :=
  .cons (by kernel_rfl) (block_b8 cm hcode) (.nil (blocks_past place_scalbnl))

noncomputable def instrs_from7 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b7 place_scalbnl :: instrs_from8

theorem blocks_from7 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scalbnl ctx (ir place_scalbnl) 7 instrs_from7 :=
  .cons (by kernel_rfl) (block_b7 cm hcode) (blocks_from8 cm hcode)

noncomputable def instrs_from6 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b6 place_scalbnl :: instrs_from7

theorem blocks_from6 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scalbnl ctx (ir place_scalbnl) 6 instrs_from6 :=
  .cons (by kernel_rfl) (block_b6 cm hcode) (blocks_from7 cm hcode)

noncomputable def instrs_from5 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b5 place_scalbnl :: instrs_from6

theorem blocks_from5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scalbnl ctx (ir place_scalbnl) 5 instrs_from5 :=
  .cons (by kernel_rfl) (block_b5 cm hcode) (blocks_from6 cm hcode)

noncomputable def instrs_from4 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b4 place_scalbnl :: instrs_from5

theorem blocks_from4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scalbnl ctx (ir place_scalbnl) 4 instrs_from4 :=
  .cons (by kernel_rfl) (block_b4 cm hcode) (blocks_from5 cm hcode)

noncomputable def instrs_from3 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b3 place_scalbnl :: instrs_from4

theorem blocks_from3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scalbnl ctx (ir place_scalbnl) 3 instrs_from3 :=
  .cons (by kernel_rfl) (block_b3 cm hcode) (blocks_from4 cm hcode)

noncomputable def instrs_from2 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b2 place_scalbnl :: instrs_from3

theorem blocks_from2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scalbnl ctx (ir place_scalbnl) 2 instrs_from2 :=
  .cons (by kernel_rfl) (block_b2 cm hcode) (blocks_from3 cm hcode)

noncomputable def instrs_from1 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b1 place_scalbnl :: instrs_from2

theorem blocks_from1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scalbnl ctx (ir place_scalbnl) 1 instrs_from1 :=
  .cons (by kernel_rfl) (block_b1 cm hcode) (blocks_from2 cm hcode)

noncomputable def instrs_from0 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b0 place_scalbnl :: instrs_from1

theorem blocks_from0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_scalbnl ctx (ir place_scalbnl) 0 instrs_from0 :=
  .cons (by kernel_rfl) (block_b0 cm hcode) (blocks_from1 cm hcode)

noncomputable def funcInstrs (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs engineMachine cm code place_scalbnl ctx (ir place_scalbnl) :=
  .ofBlocks (blocks_from0 cm hcode) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.scalbnl
