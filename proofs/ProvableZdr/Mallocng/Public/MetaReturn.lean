import ProvableZdr.Mallocng.Public.MetaResult
import ProvableZdr.Mallocng.ScratchDepth.MappedCuts

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word NumDisjoint KeptBytes savedControls)
open Prelude.Execution.CallingConvention (mxcsrControlBits)
open AllocSlot hiding blk

private theorem pair_scratch_le {c sc d v m H} (hp : HeapPre c c.call.args c.call.mem)
    (h : MetaResult c sc d v m H) (p : BitVec 128) :
    HeapFrameW c.H (ownWrites c 720) c.call.mem (memStore m (word v 4) p) H := by
  have pre := ScratchDepth.pre_at_depth hp (by decide : 720≤stackScratch)
  have sub : Within (word v 4,16) (scratchBase c 720,720) :=
    h.sp ▸ stack_within (i:=168) pre (by decide) (by decide)
  have wide := ScratchDepth.same_stack_within hp.stack.1 (by decide : 720≤stackScratch) 0
  exact ScratchDepth.bounded_stores h.frame (KeptBytes.store m (word v 4) p) h.mem.inj h.mem.sys h.mem.inv
    (hp.code ▸ h.caller.write.sub wide.1 wide.2) rfl
    (by intro w hw; obtain rfl := List.mem_singleton.mp hw; exact .inl sub)

theorem meta_null_frame_at_depth_owner {c s rs v m} (hp : HeapPre c c.call.args c.call.mem)
    (site : Meta132 c s rs (AllocSlot.blk 132 Fn.alloc_slot.b132 v m (slotFrames s))) (zero : word v 0=0) :
    ScratchDepth.MappedTail c s rs (AllocSlot.blk 132 Fn.alloc_slot.b132 v m (slotFrames s)) := by
  obtain ⟨reps,sc,d,H,h⟩ := meta_result hp site
  have sp : word v 4=d.rsp-88 := by rw [h.sp,h.input.rsp,BitVec.sub_sub]; rfl
  have sub : Within (word v 4,16) (scratchBase c,stackScratch) := h.sp ▸ stack_within hp (by decide) (by decide)
  have tail := Tail.metaNull v m zero h.mem.inv h.mem.inj sp h.input.stack.depth h.input.stack.align
    (h.caller.write.sub sub.1 sub.2) (inner_fields hp h.mem h.caller sub) h.saves h.input.ret h.control
  apply ScratchDepth.MappedTail.ready h.input tail reps
  intro o _ ret post
  obtain ⟨ax,df,store,_⟩ := post
  obtain ⟨mem,caller,_,_⟩ := pair_frame hp h 0
  exact ⟨H,slot19_of_return hp h.input ret (df ▸ h.df) (store ▸ mem) (store ▸ caller) (.failed h.input h.pages h.init (by rw [ax]; decide)) (.inl (by rw [ax]; decide)),store ▸ pair_scratch_le hp h 0,fun pos => False.elim (pos (by rw [ax]; decide))⟩

theorem meta_null_frame_at_depth {c s rs v m} (hp : HeapPre c c.call.args c.call.mem)
    (site : Meta132 c s rs (AllocSlot.blk 132 Fn.alloc_slot.b132 v m (slotFrames s))) (zero : word v 0=0) :
    ScratchDepth.SlotTailAt 720 c s rs (AllocSlot.blk 132 Fn.alloc_slot.b132 v m (slotFrames s)) :=
  (meta_null_frame_at_depth_owner hp site zero).forget

theorem meta_null_frame {c s rs v m} (hp : HeapPre c c.call.args c.call.mem)
    (site : Meta132 c s rs (AllocSlot.blk 132 Fn.alloc_slot.b132 v m (slotFrames s))) (zero : word v 0=0) :
    SlotTail c s rs (AllocSlot.blk 132 Fn.alloc_slot.b132 v m (slotFrames s)) :=
  (meta_null_frame_at_depth hp site zero).forget

theorem meta_issued_frame {c s rs v m} (hp : HeapPre c c.call.args c.call.mem)
    (site : Meta132 c s rs (AllocSlot.blk 132 Fn.alloc_slot.b132 v m (slotFrames s))) (nz : word v 0≠0) :
    Writable image.code m (word v 4) 16 ∧ (word v 4).toNat % 16=0 ∧
    ∀ w, let z := memStore m (word v 4) (pairOf (word v 0))
         word w 5=word v 0 → word w 13=((word v 13).setWidth 32 <<< 4).signExtend 64 →
         (∀ i (hi : i<Reg.count), i≠5 → i≠13 → i≠19 → i≠24 → w[i]=v[i]) →
         ∃ sc d H, Issued c sc d w z H := by
  obtain ⟨_,sc,d,H,h⟩ := meta_result hp site
  obtain ⟨stack,recSite⟩ := result_stack hp h
  have sub : Within (word v 4,16) (scratchBase c,stackScratch) := h.sp ▸ stack_within hp (by decide) (by decide)
  have wr := h.caller.write.sub sub.1 sub.2
  refine ⟨wr,recSite.align,?_⟩
  intro w z rbp stride rest
  let p := pairOf (word v 0)
  have kb := KeptBytes.store m (word v 4) p
  obtain ⟨mem,caller,saves,req⟩ := pair_frame hp h p
  have sp : word w 4=word v 4 := congrArg (Value.get 64) (rest 4 (by decide) (by decide) (by decide) (by decide) (by decide))
  have rq : word w 4+16=c.call.rsp-152 := by rw [sp,h.sp]; bv_omega
  have request := stack_within (i:=152) (n:=8) hp (by decide) (by decide)
  obtain ⟨a,issued,unused⟩ := h.issued nz
  obtain ⟨r,hr,_,inside,low⟩ := h.mem.inv.1.layout.slot_region a
  have linkZone : Within (word v 0,16) r.range :=
    (show Within (word v 0,16) (word v 0,metaBytes) from ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : 16≤metaBytes) _⟩).trans inside
  have ext : Within (word v 4,16) (scratchBase c,stackScratch+8) := ⟨sub.1,by have := sub.2; dsimp only at *; omega⟩
  have link := kb.load_disj (a:=word v 0) (n:=128) h.mem.inj (Nat.le_trans linkZone.2 low) (by
    intro b hb; obtain rfl := List.mem_singleton.mp hb
    exact ⟨wr.1,NumDisjoint.within linkZone ext (h.caller.stackRegions r hr)⟩)
  have cls := (h.input.chosen.fits h.input.small).1
  have val : ∀ j, j<48 → ((BitVec.ofNat 64 (sizeClass j)).setWidth 32 <<< 4).signExtend 64 =
      BitVec.ofNat 64 (16*sizeClass j) := by decide
  have inner : RecursiveSite H z (word w 4) := by
    rw [sp]; exact {recSite with rd := kb.readable recSite.rd,wr := kb.writable recSite.wr}
  refine ⟨sc,d,H,h.pages,h.init,h.vacancies,h.input,mem,pair_scratch_le hp h p,caller,(congrArg (Value.get 1) (rest 22 (by decide) (by decide) (by decide) (by decide) (by decide))).trans h.df,
    rbp ▸ issued,rbp ▸ unused,h.empty,rbp ▸ link.trans (h.zero nz),?_,
    (congrArg (Value.get 64) (rest 12 (by decide) (by decide) (by decide) (by decide) (by decide))).trans h.class12,
    (congrArg (Value.get 64) (rest 14 (by decide) (by decide) (by decide) (by decide) (by decide))).trans h.class14,
    (congrArg (Value.get 64) (rest 15 (by decide) (by decide) (by decide) (by decide) (by decide))).trans h.context,
    stride.trans (h.units ▸ val sc cls),rq ▸ caller.read.sub request.1 request.2,rq ▸ req,inner,stack,saves,?_,?_⟩
  · rw [sp,rbp]; exact memLoad_memStore_kernel image.code m _ (by decide) (by decide) _ wr
  · rw [sp,h.sp,h.input.rsp,BitVec.sub_sub]; rfl
  · apply Eq.trans _ h.control
    exact Prod.ext (congrArg (Value.get 64) (rest 53 (by decide) (by decide) (by decide) (by decide) (by decide)))
      (congrArg (fun t : Value => mxcsrControlBits (t.get 32)) (rest 39 (by decide) (by decide) (by decide) (by decide) (by decide)))

end ProvableZdr.Mallocng.Malloc.Public
