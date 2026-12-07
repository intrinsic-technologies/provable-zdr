import ProvableZdr.Gate.Contracts.CallSetup.PathInterior

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate

private def predecessorOK (b : BlockSpan) : Prop :=
  ∀ j : Fin b.steps, previousStart (b.pc (j.val+1)).toNat = some (b.pc j.val).toNat ∧
    markedBranchTarget (b.pc (j.val+1)).toNat = false ∧
    (b.pc (j.val+1)).toNat ∉ ReleasePC.repeatString

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

set_option maxRecDepth 8192 in
private theorem row00 : predecessorOK (callBlocks[0]'(by decide +kernel)) := by
  unfold predecessorOK
  decide +kernel

set_option maxRecDepth 8192 in
private theorem row01 : predecessorOK (callBlocks[1]'(by decide +kernel)) := by
  unfold predecessorOK
  decide +kernel

set_option maxRecDepth 8192 in
private theorem row02 : predecessorOK (callBlocks[2]'(by decide +kernel)) := by
  unfold predecessorOK
  decide +kernel

set_option maxRecDepth 8192 in
private theorem row03 : predecessorOK (callBlocks[3]'(by decide +kernel)) := by
  unfold predecessorOK
  decide +kernel

set_option maxRecDepth 8192 in
private theorem row04 : predecessorOK (callBlocks[4]'(by decide +kernel)) := by
  unfold predecessorOK
  decide +kernel

set_option maxRecDepth 8192 in
private theorem row05 : predecessorOK (callBlocks[5]'(by decide +kernel)) := by
  unfold predecessorOK
  decide +kernel

set_option maxRecDepth 8192 in
private theorem row06 : predecessorOK (callBlocks[6]'(by decide +kernel)) := by
  unfold predecessorOK
  decide +kernel

set_option maxRecDepth 8192 in
private theorem row07 : predecessorOK (callBlocks[7]'(by decide +kernel)) := by
  unfold predecessorOK
  decide +kernel

set_option maxRecDepth 8192 in
private theorem row08 : predecessorOK (callBlocks[8]'(by decide +kernel)) := by
  unfold predecessorOK
  decide +kernel

set_option maxRecDepth 8192 in
private theorem row09 : predecessorOK (callBlocks[9]'(by decide +kernel)) := by
  unfold predecessorOK
  decide +kernel

set_option maxRecDepth 8192 in
private theorem row10 : predecessorOK (callBlocks[10]'(by decide +kernel)) := by
  unfold predecessorOK
  decide +kernel

set_option maxRecDepth 8192 in
private theorem row11 : predecessorOK (callBlocks[11]'(by decide +kernel)) := by
  unfold predecessorOK
  decide +kernel

set_option maxRecDepth 8192 in
private theorem row12 : predecessorOK (callBlocks[12]'(by decide +kernel)) := by
  unfold predecessorOK
  decide +kernel

set_option maxRecDepth 8192 in
private theorem row13 : predecessorOK (callBlocks[13]'(by decide +kernel)) := by
  unfold predecessorOK
  decide +kernel

set_option maxRecDepth 8192 in
private theorem row14 : predecessorOK (callBlocks[14]'(by decide +kernel)) := by
  unfold predecessorOK
  decide +kernel

set_option maxRecDepth 8192 in
private theorem row15 : predecessorOK (callBlocks[15]'(by decide +kernel)) := by
  unfold predecessorOK
  decide +kernel

set_option maxRecDepth 8192 in
private theorem row16 : predecessorOK (callBlocks[16]'(by decide +kernel)) := by
  unfold predecessorOK
  decide +kernel

set_option maxRecDepth 8192 in
private theorem row17 : predecessorOK (callBlocks[17]'(by decide +kernel)) := by
  unfold predecessorOK
  decide +kernel

set_option maxRecDepth 8192 in
private theorem row18 : predecessorOK (callBlocks[18]'(by decide +kernel)) := by
  unfold predecessorOK
  decide +kernel

set_option maxRecDepth 8192 in
private theorem row19 : predecessorOK (callBlocks[19]'(by decide +kernel)) := by
  unfold predecessorOK
  decide +kernel

private theorem predecessors {b} (member : b ∈ callBlocks) : predecessorOK b := by
  simp only [callBlocks,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row00
  · exact row01
  · exact row02
  · exact row03
  · exact row04
  · exact row05
  · exact row06
  · exact row07
  · exact row08
  · exact row09
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19

/-- The actual placed predecessor and all target exclusions hold for every
interior position of all twenty measured crypto callers. -/
theorem crypto_caller_protected {b : BlockSpan} (member : b ∈ callBlocks) : ProtectedInterior b.path := by
  intro j
  obtain ⟨lo,hi,crypto,indirect,saved⟩ := call_block_interior member j
  obtain ⟨previous,direct,_⟩ := predecessors member j
  change pathInteriorClear (b.pc j.val).toNat (b.pc (j.val+1)).toNat = true
  simpa [pathInteriorClear,Bool.and_eq_true,List.any_eq_true,and_assoc] using
    And.intro lo ⟨hi,previous,direct,indirect,saved,fun a b c => crypto (a,b,c)⟩

theorem crypto_caller_single {b : BlockSpan} (member : b ∈ callBlocks) (j : Fin b.steps) :
    (b.pc (j.val+1)).toNat ∉ ReleasePC.repeatString := (predecessors member j).2.2

end ProvableZdr.Gate.Proof.CallSetup
