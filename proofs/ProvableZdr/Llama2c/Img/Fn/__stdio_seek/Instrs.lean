/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.__stdio_seek
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Sections
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.__stdio_seek

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def o_b0_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 0) (movR32M32LowEffect (π.pc code 0) 7 (.base 7 (.d8 0x78))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataLoadPre (π.pc code 0) (fun s => AddrMode.addr (.base 7 (.d8 0x78)) s ((π.pc code 0) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 0) 7 (.base 7 (.d8 0x78))) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b0_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 0)) (place___stdio_seek.pc code 0)
      [0x8B, 0x7F, 0x78] (o_b0_0 place___stdio_seek)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place___stdio_seek.pc code 1) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___stdio_seek.pc code 0) (ForAllInputs (DataLoadPre (place___stdio_seek.pc code 0) (fun s => AddrMode.addr (.base 7 (.d8 0x78)) s ((place___stdio_seek.pc code 0) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (place___stdio_seek.pc code 0) 7 (.base 7 (.d8 0x78)))
      [.gpr 7] [] [.reg 7, .rip] :=
    ((movR32M32LowEffect_footprint (place___stdio_seek.pc code 0) 7 (.base 7 (.d8 0x78))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x7F, 0x78]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place___stdio_seek.pc code 0) 7 (.base 7 (.d8 0x78)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place___stdio_seek.pc code 0) 7 (.base 7 (.d8 0x78)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___stdio_seek.pc code 1) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b0 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.fn "__lseek", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)

theorem last_b0 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___stdio_seek ctx (ir place___stdio_seek)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (place___stdio_seek.pc code 1)
      [0xE9, 0x63, 0x1A, 0x00, 0x00] (t_b0 place___stdio_seek) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x63, 0x1A, 0x00, 0x00])
    (fun hl => (jmp_rel32_effect_step_data (place___stdio_seek.pc code 1) 0x1a63 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___stdio_seek.pc code 1) 0x1a63 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmpFn (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___stdio_seek.sym "__lseek") (by kernel_decide) (by kernel_decide) (by kernel_decide)

noncomputable def instrs_b0 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 0)) (π.pc code 0) [0x8B, 0x7F, 0x78] (o_b0_0 π)
    (.last rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) [0xE9, 0x63, 0x1A, 0x00, 0x00] 1 (t_b0 π))

theorem instrs_b0_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___stdio_seek ctx (ir place___stdio_seek)) blockCode (instrs_b0 place___stdio_seek) :=
  .cons (instr_b0_0 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b0 cm blockCode) (List.cons_ne_nil _ _))

theorem code_b0 : ∀ x ∈ codeRange (place___stdio_seek.blockAddr code 0) (instrs_b0 place___stdio_seek).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xdff7 8 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___stdio_seek ctx (ir place___stdio_seek) 0 (b0 place___stdio_seek) (instrs_b0 place___stdio_seek) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b0_lockstep cm _, fun x hx => hcode x (code_b0 x hx)⟩

noncomputable def instrs_from0 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  [instrs_b0 place___stdio_seek]

theorem blocks_from0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___stdio_seek ctx (ir place___stdio_seek) 0 instrs_from0 :=
  .cons (by kernel_rfl) (block_b0 cm hcode) (.nil (blocks_past place___stdio_seek))

noncomputable def funcInstrs (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs engineMachine cm code place___stdio_seek ctx (ir place___stdio_seek) :=
  .ofBlocks (blocks_from0 cm hcode) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__stdio_seek
