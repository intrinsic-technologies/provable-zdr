/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.strerror
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Instructions.MovSeg.Triple
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Sections
import X86Proofs.Lift.Seg
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.strerror

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def o_b0_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 0) (movR64SegM64Effect (π.pc code 0) 9 .fs 0 (.abs none 0 0x0)) (EffectPart.reads (.reg (.gpr 0)) [.fsBase] []) (.reg (.gpr 0))) #v[53]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataLoadPre (π.pc code 0) (fun s => segBase (SegReg.read .fs s) + AddrMode.addr (.abs none 0 0x0) s ((π.pc code 0) + BitVec.ofNat 64 9)) 8)) (movR64SegM64Effect (π.pc code 0) 9 .fs 0 (.abs none 0 0x0)) (Reg.operands [.fsBase] [])) #v[53]
    (.nil))

theorem instr_b0_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 0)) (place_strerror.pc code 0)
      [0x64, 0x48, 0x8B, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00] (o_b0_0 place_strerror)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strerror.pc code 1) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_strerror.pc code 0) (ForAllInputs (DataLoadPre (place_strerror.pc code 0) (fun s => segBase (SegReg.read .fs s) + AddrMode.addr (.abs none 0 0x0) s ((place_strerror.pc code 0) + BitVec.ofNat 64 9)) 8)) (movR64SegM64Effect (place_strerror.pc code 0) 9 .fs 0 (.abs none 0 0x0))
      [.fsBase] [] [.reg 0, .rip] :=
    ((movR64SegM64Effect_footprint (place_strerror.pc code 0) 9 .fs 0 (.abs none 0 0x0)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_segAddr (by decide) rfl)))
  have r0 := engine_runsEffect_segLoad_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x64, 0x48, 0x8B, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00]) (seg := .fs)
    (addr := fun s => AddrMode.addr (.abs none 0 0x0) s ((place_strerror.pc code 0) + BitVec.ofNat 64 9)) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_seg_m64_effect_step_data (place_strerror.pc code 0) .fs 0x48 (by kernel_decide) 0 (.abs none 0 0x0) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_seg_m64_effect_exact_data (place_strerror.pc code 0) .fs 0x48 (by kernel_decide) 0 (.abs none 0 0x0) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_strerror.pc code 1) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1) (movR64M64Effect (π.pc code 1) 6 (.base 0 (.d32 0xa8))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataLoadPre (π.pc code 1) (fun s => AddrMode.addr (.base 0 (.d32 0xa8)) s ((π.pc code 1) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1) 6 (.base 0 (.d32 0xa8))) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b0_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strerror.pc code 1)
      [0x48, 0x8B, 0xB0, 0xA8, 0x00, 0x00, 0x00] (o_b0_1 place_strerror)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strerror.pc code 2) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_strerror.pc code 1) (ForAllInputs (DataLoadPre (place_strerror.pc code 1) (fun s => AddrMode.addr (.base 0 (.d32 0xa8)) s ((place_strerror.pc code 1) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (place_strerror.pc code 1) 6 (.base 0 (.d32 0xa8)))
      [.gpr 0] [] [.reg 6, .rip] :=
    ((movR64M64Effect_footprint (place_strerror.pc code 1) 6 (.base 0 (.d32 0xa8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0xB0, 0xA8, 0x00, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_strerror.pc code 1) 0x48 (by kernel_decide) 6 (.base 0 (.d32 0xa8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_strerror.pc code 1) 0x48 (by kernel_decide) 6 (.base 0 (.d32 0xa8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_strerror.pc code 2) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b0 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .terminate (.br ⟨.fn "__strerror_l", RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)

theorem last_b0 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place_strerror ctx (ir place_strerror)) rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_strerror.pc code 2)
      [0xE9, 0xBF, 0xFF, 0xFF, 0xFF] (t_b0 place_strerror) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xBF, 0xFF, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place_strerror.pc code 2) 0xffffffbf (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place_strerror.pc code 2) 0xffffffbf (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmpFn (n := 59) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place_strerror.sym "__strerror_l") (by kernel_decide) (by kernel_decide) (by kernel_decide)

noncomputable def instrs_b0 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 0)) (π.pc code 0) [0x64, 0x48, 0x8B, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00] (o_b0_0 π)
    (.cons rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 1) [0x48, 0x8B, 0xB0, 0xA8, 0x00, 0x00, 0x00] (o_b0_1 π)
    (.last rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (π.pc code 2) [0xE9, 0xBF, 0xFF, 0xFF, 0xFF] 1 (t_b0 π)))

theorem instrs_b0_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_strerror ctx (ir place_strerror)) blockCode (instrs_b0 place_strerror) :=
  .cons (instr_b0_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_1 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b0 cm blockCode) (List.cons_ne_nil _ _)))

theorem code_b0 : ∀ x ∈ codeRange (place_strerror.blockAddr code 0) (instrs_b0 place_strerror).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xbb0b 21 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_strerror ctx (ir place_strerror) 0 (b0 place_strerror) (instrs_b0 place_strerror) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b0_lockstep cm _, fun x hx => hcode x (code_b0 x hx)⟩

noncomputable def instrs_from0 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  [instrs_b0 place_strerror]

theorem blocks_from0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_strerror ctx (ir place_strerror) 0 instrs_from0 :=
  .cons (by kernel_rfl) (block_b0 cm hcode) (.nil (blocks_past place_strerror))

noncomputable def funcInstrs (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs engineMachine cm code place_strerror ctx (ir place_strerror) :=
  .ofBlocks (blocks_from0 cm hcode) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.strerror
