import ProvableZdr.Mallocng.AllocSlot.Common
import ProvableZdr.Mallocng.AllocSlot.MapRounding
import ProvableZdr.Llama2c.Img.Evals180
import ProvableZdr.Llama2c.Img.Evals181

namespace ProvableZdr.Mallocng.AllocSlot

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs)

theorem mapLocal {dst : Nat} {body : Placement → Body KernelData}
    (found : (Fn.alloc_slot.ir place_alloc_slot).blocks dst = some (body place_alloc_slot))
    (pc : Nat) (w : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    Thread.transfer image "alloc_slot" pc s (.jump ⟨.local dst,w,m⟩) = .next (blk dst body w m s) := by
  simp only [Thread.transfer_jump_local,Thread.enter_of_func func_alloc_slot,found,Option.map_some,Thread.Outcome.ofOption_some]

theorem foundPlan60 : (Fn.alloc_slot.ir place_alloc_slot).blocks 60 = some (Fn.alloc_slot.b60 place_alloc_slot) := rfl
theorem foundPlan61 : (Fn.alloc_slot.ir place_alloc_slot).blocks 61 = some (Fn.alloc_slot.b61 place_alloc_slot) := rfl
theorem foundPlan62 : (Fn.alloc_slot.ir place_alloc_slot).blocks 62 = some (Fn.alloc_slot.b62 place_alloc_slot) := rfl
theorem foundPlan63 : (Fn.alloc_slot.ir place_alloc_slot).blocks 63 = some (Fn.alloc_slot.b63 place_alloc_slot) := rfl
theorem foundPlan64 : (Fn.alloc_slot.ir place_alloc_slot).blocks 64 = some (Fn.alloc_slot.b64 place_alloc_slot) := rfl
theorem foundPlan65 : (Fn.alloc_slot.ir place_alloc_slot).blocks 65 = some (Fn.alloc_slot.b65 place_alloc_slot) := rfl

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word)

set_option maxRecDepth 10000

/-- The candidate size tests retain the allocator's callee saves, stack,
direction flag and original request. -/
def mapPlanRegs (v : Regs) : List Value :=
  [v[4], v[5], v[7], v[12], v[13], v[14], v[15], v[22], v[39], v[53]]

def MapPlanKeeps (v w : Regs) : Prop := mapPlanRegs w = mapPlanRegs v

theorem MapPlanKeeps.trans {v w u} (a : MapPlanKeeps v w) (b : MapPlanKeeps w u) : MapPlanKeeps v u :=
  Eq.trans b a

theorem MapPlanKeeps.request {v w} (k : MapPlanKeeps v w) : word w 7 = word v 7 :=
  congrArg (fun vs => Value.get 64 (List.getD vs 2 v[7])) k

theorem MapPlanKeeps.stride {v w} (k : MapPlanKeeps v w) : word w 13 = word v 13 :=
  congrArg (fun vs => Value.get 64 (List.getD vs 4 v[13])) k

theorem b59_mapSize (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    let take := (!(testFlags ((word v 6).setWidth 32 &&& (word v 6).setWidth 32)).ZF.getD false)
    ∃ w, (blk 59 Fn.alloc_slot.b59 v m s).blockStep image = .next
        (if take then blk 65 Fn.alloc_slot.b65 w m s else blk 60 Fn.alloc_slot.b60 w m s) ∧
      word w 10 = mapRound (word v 2 * word v 13) 16 ∧ word w 3 = word v 3 ∧ MapPlanKeeps v w := by
  intro take
  have out := Fn.alloc_slot.b59_eval image.code m place_alloc_slot v
  cases h : take <;> unfold take word at h
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at out
    rw [Thread.blockStep_enter func_alloc_slot, out]
    exact ⟨_, mapLocal foundPlan60 _ _ _ _, (BitVec.setWidth_eq _).trans (groupMapRound (word v 2 * word v 13)), rfl, rfl⟩
  · rw [ite_eq_left h] at out
    rw [Thread.blockStep_enter func_alloc_slot, out]
    exact ⟨_, mapLocal foundPlan65 _ _ _ _, (BitVec.setWidth_eq _).trans (groupMapRound (word v 2 * word v 13)), rfl, rfl⟩

theorem b60_mapCount (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    let take := (testFlags ((word v 8).setWidth 8 &&& (word v 8).setWidth 8)).ZF.getD false
    ∃ w, (blk 60 Fn.alloc_slot.b60 v m s).blockStep image = .next
        (if take then blk 65 Fn.alloc_slot.b65 w m s else blk 61 Fn.alloc_slot.b61 w m s) ∧
      word w 10 = word v 10 ∧ word w 3 = word v 3 ∧ MapPlanKeeps v w := by
  intro take
  have out := Fn.alloc_slot.b60_eval image.code m place_alloc_slot v
  cases h : take <;> unfold take word at h
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at out
    rw [Thread.blockStep_enter func_alloc_slot, out]
    exact ⟨_, mapLocal foundPlan61 _ _ _ _, rfl, rfl, rfl⟩
  · rw [ite_eq_left h] at out
    rw [Thread.blockStep_enter func_alloc_slot, out]
    exact ⟨_, mapLocal foundPlan65 _ _ _ _, rfl, rfl, rfl⟩

end ProvableZdr.Mallocng.AllocSlot
