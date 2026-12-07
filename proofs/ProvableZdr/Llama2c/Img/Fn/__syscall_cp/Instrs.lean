/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.__syscall_cp
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Sections
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.__syscall_cp

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def t_b0 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.br ⟨.fn "__syscall_cp_c", RegMap.args (entryMap (live 0)) 55⟩)

theorem last_b0 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___syscall_cp ctx (ir place___syscall_cp)) (entryMap (live 0)) (place___syscall_cp.pc code 0)
      [0xE9, 0xE1, 0xFF, 0xFF, 0xFF] (t_b0 place___syscall_cp) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xE1, 0xFF, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place___syscall_cp.pc code 0) 0xffffffe1 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___syscall_cp.pc code 0) 0xffffffe1 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmpFn (n := 55) r0 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___syscall_cp.sym "__syscall_cp_c") (by kernel_decide) (by kernel_decide) (by kernel_decide)

noncomputable def instrs_b0 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .last (entryMap (live 0)) (π.pc code 0) [0xE9, 0xE1, 0xFF, 0xFF, 0xFF] 1 (t_b0 π)

theorem instrs_b0_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place___syscall_cp ctx (ir place___syscall_cp)) blockCode (instrs_b0 place___syscall_cp) :=
  .last (last_b0 cm blockCode) (List.cons_ne_nil _ _)

theorem code_b0 : ∀ x ∈ codeRange (place___syscall_cp.blockAddr code 0) (instrs_b0 place___syscall_cp).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xb69a 5 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place___syscall_cp ctx (ir place___syscall_cp) 0 (b0 place___syscall_cp) (instrs_b0 place___syscall_cp) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b0_lockstep cm _, fun x hx => hcode x (code_b0 x hx)⟩

noncomputable def instrs_from0 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  [instrs_b0 place___syscall_cp]

theorem blocks_from0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place___syscall_cp ctx (ir place___syscall_cp) 0 instrs_from0 :=
  .cons (by kernel_rfl) (block_b0 cm hcode) (.nil (blocks_past place___syscall_cp))

noncomputable def funcInstrs (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs engineMachine cm code place___syscall_cp ctx (ir place___syscall_cp) :=
  .ofBlocks (blocks_from0 cm hcode) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__syscall_cp
