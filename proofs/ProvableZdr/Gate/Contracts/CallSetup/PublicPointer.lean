import ProvableZdr.Gate.Contracts.CallSetup.StackAddress
import ProvableZdr.Gate.Contracts.CallSetup.StackWordRule
import ProvableZdr.Gate.Contracts.CallSetup.AssignmentRule
import ProvableZdr.Gate.Contracts.CallSetup.PointWordCallers

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess Crypto
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private noncomputable def publicBlock : BlockSpan := callBlocks[4]'(by decide +kernel)

private def scalarAddress : AssignmentRule :=
  gate_assignment 0x401858, 8, .rax, .stack 0x80,
    (lea_r64_effect_step _ 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)),
    (lea_r64_effect_exact _ 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide))

private noncomputable def scalarPointer : StackWordRule :=
  stack_word (storeEffects01[50]'(by decide +kernel)), 0xd0, .copy .rax

/-- The first public-key descriptor points to the stack copy of the validated
scalar. Its pointer is computed by LEA and then stored at RSP + 0xd0. -/
theorem first_public_pointer (coverage : GateTransferCoverage) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (ip : s.RIP = 0x40191a) : Control.frameWord s 0x447aa0 0x447a50 := by
  have mem : publicBlock ∈ callBlocks := List.getElem_mem ..
  let j := publicBlock.steps-19
  apply StackWordRule.at_call mem coverage scalarPointer j 0x447a50 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) localStores01 _ [] (by decide +kernel)
    (by decide +kernel) (by decide) _ inv sel ip
  · intro r hr
    apply List.mem_map_of_mem
    simp [dispatcherLocalStores,hr]
  · intro h s w prior active pc
    exact stack_address_after mem coverage (publicBlock.steps-20) (by decide +kernel) scalarAddress 0x80
      (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) prior active pc

/-- `first_public_pointer` on this history's classified edges. -/
theorem first_public_pointer_on {h s w} (transfers : PriorTransfers h) (inv : Invariant installed h s w)
    (sel : Control.selected s) (ip : s.RIP = 0x40191a) : Control.frameWord s 0x447aa0 0x447a50 := by
  have mem : publicBlock ∈ callBlocks := List.getElem_mem ..
  let j := publicBlock.steps-19
  apply StackWordRule.at_call_split mem scalarPointer j 0x447a50 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) localStores01 _ [] (by decide +kernel)
    (by decide +kernel) (by decide) _ transfers inv sel ip
  · intro r hr
    apply List.mem_map_of_mem
    simp [dispatcherLocalStores,hr]
  · intro pre x post c split prior active pc
    exact stack_address_after_on mem (publicBlock.steps-20) (by decide +kernel) scalarAddress 0x80
      (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (PriorTransfers.prefix (b := x :: post) (split ▸ transfers)) prior active pc

end ProvableZdr.Gate.Proof.CallSetup
