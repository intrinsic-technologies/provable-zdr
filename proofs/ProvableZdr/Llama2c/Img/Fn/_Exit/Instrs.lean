/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn._Exit
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Sections
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn._Exit

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def o_b0_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 0) (movsxdR64R32Effect (π.pc code 0) 3 7 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movsxdR64R32Effect (π.pc code 0) 3 7 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b0_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 0)) (place__Exit.pc code 0)
      [0x48, 0x63, 0xFF] (o_b0_0 place__Exit)
      rmap%[(2, 2), (6, 6), (7, 55), (8, 8), (9, 9)] (place__Exit.pc code 1) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place__Exit.pc code 0) (fun s => s.RIP = (place__Exit.pc code 0)) (movsxdR64R32Effect (place__Exit.pc code 0) 3 7 7)
      [.gpr 7] [] [.reg 7, .rip] :=
    ((movsxdR64R32Effect_footprint (place__Exit.pc code 0) 3 7 7).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x63, 0xFF]) f0
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step (place__Exit.pc code 0) 0x48 (by kernel_decide) 0xff (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact (place__Exit.pc code 0) 0x48 (by kernel_decide) 0xff (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(2, 2), (6, 6), (7, 55), (8, 8), (9, 9)]) (p' := place__Exit.pc code 1) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b0 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 1) (movR32Imm32Effect (π.pc code 1) 5 0 0xe7) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR32Imm32Effect (π.pc code 1) 5 0 0xe7) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 57), (2, 2), (6, 6), (7, 55), (8, 8), (9, 9)] 59⟩)))

theorem last_b0 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place__Exit ctx (ir place__Exit)) rmap%[(2, 2), (6, 6), (7, 55), (8, 8), (9, 9)] (place__Exit.pc code 1)
      [0xB8, 0xE7, 0x00, 0x00, 0x00] (t_b0 place__Exit) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place__Exit.pc code 1) (fun s => s.RIP = (place__Exit.pc code 1)) (movR32Imm32Effect (place__Exit.pc code 1) 5 0 0xe7)
      [] [] [.reg 0, .rip] :=
    ((movR32Imm32Effect_footprint (place__Exit.pc code 1) 5 0 0xe7).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xB8, 0xE7, 0x00, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place__Exit.pc code 1) 0xb8 (by kernel_decide) 0xe7) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place__Exit.pc code 1) 0xb8 (by kernel_decide) 0xe7) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 58) (ρ' := rmap%[(0, 57), (2, 2), (6, 6), (7, 55), (8, 8), (9, 9)]) (p' := (place__Exit.pc code 2)) f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 59) (by kernel_rfl) (by kernel_decide))

noncomputable def t_b1 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 1)) 55⟩ { target := .local 2, kept := #v[], arity := rfl, guard := none })

noncomputable def t_b2 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.out (π.pc code 3) (movR32Imm32Effect (π.pc code 3) 5 2 0x3c) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR32Imm32Effect (π.pc code 3) 5 2 0x3c) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 3, RegMap.args [(2, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10)] 57⟩)))

theorem last_b2 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place__Exit ctx (ir place__Exit)) (entryMap (live 2)) (place__Exit.pc code 3)
      [0xBA, 0x3C, 0x00, 0x00, 0x00] (t_b2 place__Exit) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place__Exit.pc code 3) (fun s => s.RIP = (place__Exit.pc code 3)) (movR32Imm32Effect (place__Exit.pc code 3) 5 2 0x3c)
      [] [] [.reg 2, .rip] :=
    ((movR32Imm32Effect_footprint (place__Exit.pc code 3) 5 2 0x3c).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBA, 0x3C, 0x00, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place__Exit.pc code 3) 0xba (by kernel_decide) 0x3c) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place__Exit.pc code 3) 0xba (by kernel_decide) 0x3c) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 55) (InstrLastInside.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 56) (ρ' := rmap%[(2, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10)]) (p' := (place__Exit.pc code 4)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 57) (by kernel_rfl) (by kernel_decide))

noncomputable def t_b3 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 0 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 55), (2, 2), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10)] 57⟩)))

theorem last_b3 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place__Exit ctx (ir place__Exit)) (entryMap (live 3)) (place__Exit.pc code 4)
      [0x48, 0x89, 0xD0] (t_b3 place__Exit) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place__Exit.pc code 4) (fun s => s.RIP = (place__Exit.pc code 4)) (movR64R64Effect (place__Exit.pc code 4) 0 2)
      [.gpr 2] [] [.reg 0, .rip] :=
    ((movR64R64Effect_footprint (place__Exit.pc code 4) 0 2).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xD0]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place__Exit.pc code 4) 0x48 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place__Exit.pc code 4) 0x48 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 55) (InstrLastInside.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 56) (ρ' := rmap%[(0, 55), (2, 2), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10)]) (p' := (place__Exit.pc code 5)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 57) (by kernel_rfl) (by kernel_decide))

noncomputable def t_b4 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 4)) 55⟩ { target := .local 5, kept := #v[], arity := rfl, guard := none })

noncomputable def t_b5 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.br ⟨.local 3, RegMap.args (entryMap (live 5)) 55⟩)

theorem last_b5 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place__Exit ctx (ir place__Exit)) (entryMap (live 5)) (place__Exit.pc code 6)
      [0xEB, 0xF9] (t_b5 place__Exit) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0xF9])
    (fun hl => (jmp_rel8_effect_step_data (place__Exit.pc code 6) 0xf9 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place__Exit.pc code 6) 0xf9 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 55) r0 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place__Exit.blockAddr code 3) (by kernel_rfl) (by kernel_decide)

noncomputable def instrs_b0 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 0)) (π.pc code 0) [0x48, 0x63, 0xFF] (o_b0_0 π)
    (.last rmap%[(2, 2), (6, 6), (7, 55), (8, 8), (9, 9)] (π.pc code 1) [0xB8, 0xE7, 0x00, 0x00, 0x00] 1 (t_b0 π))

theorem instrs_b0_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place__Exit ctx (ir place__Exit)) blockCode (instrs_b0 place__Exit) :=
  .cons (instr_b0_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b0 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b0 : ∀ x ∈ codeRange (place__Exit.blockAddr code 0) (instrs_b0 place__Exit).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbb20 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place__Exit ctx (ir place__Exit) 0 (b0 place__Exit) (instrs_b0 place__Exit) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b0_lockstep cm _, fun x hx => hcode x (code_b0 x hx)⟩

noncomputable def instrs_b1 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 1)) (π.pc code 2) [0x0F, 0x05] 1 (t_b1 π)

theorem instrs_b1_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place__Exit ctx (ir place__Exit)) blockCode (instrs_b1 place__Exit) :=
  .kernel .sys (by kernel_rfl) (by kernel_decide)

theorem code_b1 : ∀ x ∈ codeRange (place__Exit.blockAddr code 1) (instrs_b1 place__Exit).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbb28 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place__Exit ctx (ir place__Exit) 1 (b1 place__Exit) (instrs_b1 place__Exit) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b1_lockstep cm _, fun x hx => hcode x (code_b1 x hx)⟩

noncomputable def instrs_b2 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 2)) (π.pc code 3) [0xBA, 0x3C, 0x00, 0x00, 0x00] 1 (t_b2 π)

theorem instrs_b2_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place__Exit ctx (ir place__Exit)) blockCode (instrs_b2 place__Exit) :=
  .last (last_b2 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b2 : ∀ x ∈ codeRange (place__Exit.blockAddr code 2) (instrs_b2 place__Exit).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbb2a 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place__Exit ctx (ir place__Exit) 2 (b2 place__Exit) (instrs_b2 place__Exit) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b2_lockstep cm _, fun x hx => hcode x (code_b2 x hx)⟩

noncomputable def instrs_b3 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 3)) (π.pc code 4) [0x48, 0x89, 0xD0] 1 (t_b3 π)

theorem instrs_b3_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place__Exit ctx (ir place__Exit)) blockCode (instrs_b3 place__Exit) :=
  .last (last_b3 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b3 : ∀ x ∈ codeRange (place__Exit.blockAddr code 3) (instrs_b3 place__Exit).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbb2f 3 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place__Exit ctx (ir place__Exit) 3 (b3 place__Exit) (instrs_b3 place__Exit) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b3_lockstep cm _, fun x hx => hcode x (code_b3 x hx)⟩

noncomputable def instrs_b4 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 4)) (π.pc code 5) [0x0F, 0x05] 1 (t_b4 π)

theorem instrs_b4_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place__Exit ctx (ir place__Exit)) blockCode (instrs_b4 place__Exit) :=
  .kernel .sys (by kernel_rfl) (by kernel_decide)

theorem code_b4 : ∀ x ∈ codeRange (place__Exit.blockAddr code 4) (instrs_b4 place__Exit).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbb32 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place__Exit ctx (ir place__Exit) 4 (b4 place__Exit) (instrs_b4 place__Exit) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b4_lockstep cm _, fun x hx => hcode x (code_b4 x hx)⟩

noncomputable def instrs_b5 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 5)) (π.pc code 6) [0xEB, 0xF9] 1 (t_b5 π)

theorem instrs_b5_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place__Exit ctx (ir place__Exit)) blockCode (instrs_b5 place__Exit) :=
  .last (last_b5 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b5 : ∀ x ∈ codeRange (place__Exit.blockAddr code 5) (instrs_b5 place__Exit).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbb34 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place__Exit ctx (ir place__Exit) 5 (b5 place__Exit) (instrs_b5 place__Exit) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b5_lockstep cm _, fun x hx => hcode x (code_b5 x hx)⟩

noncomputable def instrs_from5 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  [instrs_b5 place__Exit]

theorem blocks_from5 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place__Exit ctx (ir place__Exit) 5 instrs_from5 :=
  .cons (by kernel_rfl) (block_b5 cm hcode) (.nil (blocks_past place__Exit))

noncomputable def instrs_from4 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b4 place__Exit :: instrs_from5

theorem blocks_from4 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place__Exit ctx (ir place__Exit) 4 instrs_from4 :=
  .cons (by kernel_rfl) (block_b4 cm hcode) (blocks_from5 cm hcode)

noncomputable def instrs_from3 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b3 place__Exit :: instrs_from4

theorem blocks_from3 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place__Exit ctx (ir place__Exit) 3 instrs_from3 :=
  .cons (by kernel_rfl) (block_b3 cm hcode) (blocks_from4 cm hcode)

noncomputable def instrs_from2 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b2 place__Exit :: instrs_from3

theorem blocks_from2 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place__Exit ctx (ir place__Exit) 2 instrs_from2 :=
  .cons (by kernel_rfl) (block_b2 cm hcode) (blocks_from3 cm hcode)

noncomputable def instrs_from1 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b1 place__Exit :: instrs_from2

theorem blocks_from1 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place__Exit ctx (ir place__Exit) 1 instrs_from1 :=
  .cons (by kernel_rfl) (block_b1 cm hcode) (blocks_from2 cm hcode)

noncomputable def instrs_from0 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  instrs_b0 place__Exit :: instrs_from1

theorem blocks_from0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place__Exit ctx (ir place__Exit) 0 instrs_from0 :=
  .cons (by kernel_rfl) (block_b0 cm hcode) (blocks_from1 cm hcode)

noncomputable def funcInstrs (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs engineMachine cm code place__Exit ctx (ir place__Exit) :=
  .ofBlocks (blocks_from0 cm hcode) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn._Exit
