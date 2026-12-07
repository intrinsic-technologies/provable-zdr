/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.wrapper_cmp
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Jmp
import X86Proofs.Lift.Sections
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.wrapper_cmp

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def t_b0 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.out (π.pc code 0) (jmpR64Effect 2) (EffectPart.reads (.target) [.gpr 2] []) (.target)) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataJmpRegPre (π.pc code 0) 2)) (jmpR64Effect 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.switchBr ⟨55, by decide⟩ (VM.functionEdges π ["compare_tokens", "compare"] (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57)))))

theorem last_b0 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place_wrapper_cmp ctx (ir place_wrapper_cmp)) (entryMap (live 0)) (place_wrapper_cmp.pc code 0)
      [0xFF, 0xE2] (t_b0 place_wrapper_cmp) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_wrapper_cmp.pc code 0) (ForAllInputs (DataJmpRegPre (place_wrapper_cmp.pc code 0) 2)) (jmpR64Effect 2)
      [.gpr 2] [] [.rip] :=
    ((jmpR64Effect_footprint (place_wrapper_cmp.pc code 0) 2).facts (ForAllInputs.of_stateOf (DataJmpRegPre.of_stateOf (r := 2) (by lift_reads))))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xFF, 0xE2]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (jmp_r64_effect_step_data (place_wrapper_cmp.pc code 0) 0xe2 (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (jmp_r64_effect_exact_data (place_wrapper_cmp.pc code 0) 0xe2 (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 55) (InstrLastInside.out (n := 55) f0 (.target) trivial (fun h => nomatch h) (by kernel_rfl) ?_)
  exact VM.InstrLastInside.jmpTargets (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (names := ["compare_tokens", "compare"]) f0 r0 (by kernel_decide) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide) (by kernel_decide)

noncomputable def instrs_b0 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 0)) (π.pc code 0) [0xFF, 0xE2] 1 (t_b0 π)

theorem instrs_b0_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_wrapper_cmp ctx (ir place_wrapper_cmp)) blockCode (instrs_b0 place_wrapper_cmp) :=
  .last (last_b0 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b0 : ∀ x ∈ codeRange (place_wrapper_cmp.blockAddr code 0) (instrs_b0 place_wrapper_cmp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xb08c 2 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_wrapper_cmp ctx (ir place_wrapper_cmp) 0 (b0 place_wrapper_cmp) (instrs_b0 place_wrapper_cmp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b0_lockstep cm _, fun x hx => hcode x (code_b0 x hx)⟩

noncomputable def instrs_from0 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  [instrs_b0 place_wrapper_cmp]

theorem blocks_from0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_wrapper_cmp ctx (ir place_wrapper_cmp) 0 instrs_from0 :=
  .cons (by kernel_rfl) (block_b0 cm hcode) (.nil (blocks_past place_wrapper_cmp))

noncomputable def funcInstrs (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs engineMachine cm code place_wrapper_cmp ctx (ir place_wrapper_cmp) :=
  .ofBlocks (blocks_from0 cm hcode) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.wrapper_cmp
