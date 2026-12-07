import ProvableZdr.Mallocng.ScratchDepth.SlotPrefix
import ProvableZdr.Mallocng.ScratchDepth.DedicatedFrame
import ProvableZdr.Mallocng.Public.MetaPrior

namespace ProvableZdr.Mallocng.ScratchDepth

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word KeptBytes)
open AllocSlot Malloc Malloc.Public

set_option maxRecDepth 8192 in
/-- The top-level alloc_slot metadata call follows only the prologues, a possible
dequeue, the request spill and the return-address push at offset 176. -/
theorem slot_meta_entry_frame {c sc d old v} (hp : HeapPre c c.call.args c.call.mem)
    (input : SlotInput c sc d) (needs : NeedsGroup c.H sc old) (regs : DequeuedRegs d sc v) :
    HeapFrameW c.H (ownWrites c 720) c.call.mem (metaCallMem v (freshMem d old)) (freshHeap c.H old) := by
  have pre := pre_at_depth hp (by decide : 720 ≤ stackScratch)
  obtain ⟨W,prologues,whereSaved⟩ := slot_prefix_scratch_le hp input
  have history : ∃ V, KeptBytes (saved d) (freshMem d old) V ∧ ∀ w ∈ V, LocalWrite c 720 w := by
    cases needs with
    | empty => exact ⟨[],KeptBytes.refl _ _,by simp⟩
    | exhausted g hg eq ring _ _ =>
      subst sc
      exact ⟨_,dequeue_kept _ g,fun w hw => .inr (dequeue_footprint hp hg (ring ▸ List.mem_cons_self) hw)⟩
  obtain ⟨V,dequeue,whereDequeued⟩ := history
  have sp : word v 4=c.call.rsp-168 := by rw [regs.stack,input.rsp,BitVec.sub_sub]; rfl
  have save : word v 4+16=c.call.rsp-152 := by rw [sp]; bv_omega
  have push : word v 4-8=c.call.rsp-176 := by rw [sp]; bv_omega
  have calls := (KeptBytes.store (freshMem d old) (word v 4+16) (word v 7)).trans
    (KeptBytes.store _ (word v 4-8) (0x4075e7 : BitVec 64))
  have regions : (freshHeap c.H old).regions=c.H.regions := by cases old <;> rfl
  apply (pre.localEffects regions ((prologues.trans dequeue).trans calls) ?_).2.2.1
  intro w hw
  rcases List.mem_append.mp hw with first | last
  · rcases List.mem_append.mp first with a | b
    · exact .inl ((whereSaved _ a).trans (same_stack_within pre.stack.1 (by decide : 128 ≤ 720) 0))
    · exact whereDequeued _ b
  · rcases List.mem_append.mp last with a | b
    · obtain rfl := List.mem_singleton.mp a
      exact .inl (save ▸ Malloc.stack_within (i:=152) pre (by decide) (by decide))
    · obtain rfl := List.mem_singleton.mp b
      exact .inl (push ▸ Malloc.stack_within (i:=176) pre (by decide) (by decide))

end ProvableZdr.Mallocng.ScratchDepth
