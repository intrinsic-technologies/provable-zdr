import ProvableZdr.Mallocng.Public.ParentWords

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word)
open ProvableZdr.Llama2c.StackWords (slot ranges save_kept)
open AllocSlot hiding blk

/-- The recursive parent has saved its registers and, if necessary, unlinked the exhausted head.
The caller-visible heap and the unlisted metadata slots use the original parent entry as their base. -/
structure ParentPrologue (c : HeapCall) (home : Nat) (d : Call) (H : HeapState) (sc depth : Nat)
    (old : Option Meta) : Prop where
  memory : MemoryState c (freshMem d old) (freshHeap H old)
  frame : HeapFrameW c.H (ownWrites c 720) c.call.mem (freshMem d old) (freshHeap H old)
  caller : SlotCaller c (freshMem d old) (freshHeap H old) home
  upper : ParentStackWords c depth d.mem (freshMem d old)
  held : ParentHeld H (freshHeap H old) d.mem (freshMem d old)
  ring : RingState sc H (freshHeap H old)
  vacancies : Budget.vacancies (freshHeap H old)=Budget.vacancies H
  init : (freshHeap H old).ctx.initDone=1

set_option maxRecDepth 8192 in
theorem parent_prologue {c home d H sc n depth old} (p : ParentInput c home d H sc n depth)
    (needs : NeedsGroup H sc old) (inv : HeapInv c.E (freshMem d old) (freshHeap H old)) :
    ParentPrologue c home d H sc depth old := by
  have body : HeapStores H (saved d) (freshMem d old) ∧ RingState sc H (freshHeap H old) := by
    cases needs with
    | empty => exact ⟨HeapStores.refl _ _,RingState.refl _ _⟩
    | exhausted g hg hc ring _ _ =>
      subst sc
      have member : g.addr∈H.rings g.sc := ring ▸ List.mem_cons_self
      exact ⟨⟨_,dequeue_kept (saved d) g,fun _ hw =>
        ⟨dequeue_footprint_wf p.memory.inv.1 hg member hw,ring_dequeue_writes p.memory.inv.1 hg member hw⟩⟩,
        RingState.dequeue H g⟩
  obtain ⟨W,edits,sites⟩ := body.1
  have all (w) (hw : w∈ranges d (spills d)++W) : ScratchDepth.SlotStore c H (entryOffset depth) w := by
    rcases List.mem_append.mp hw with stk|ring
    · exact .inl (parent_spill_at_depth p stk)
    · exact .inr (sites w ring).1
  have kb := (save_kept d (spills d) d.mem).trans edits
  obtain ⟨fr,caller⟩ := inner_store_frame p.publicPre p.memory p.caller kb (fun w hw => ParentWrite.inner p.positive (all w hw).wide)
    inv (by cases old <;> rfl) (by cases old <;> rfl) (by cases old <;> rfl)
  have cap : entryOffset depth≤stackScratch := by have := p.levels;unfold entryOffset stackScratch;omega
  have tight := ScratchDepth.slot_stores_frame (J:=freshHeap H old) p.publicPre p.memory p.caller p.frame kb all (by cases old <;> rfl)
  exact ⟨fr,tight,caller,parent_upper_kept p.publicPre p.memory p.caller cap kb (fun w hw => (all w hw).wide),parent_reuse_held p body.2 body.1,
    body.2,by cases old with | none => rfl | some g => exact Budget.dequeue_vacancies H g,by cases old <;> exact p.init⟩

end ProvableZdr.Mallocng.Malloc.Public
