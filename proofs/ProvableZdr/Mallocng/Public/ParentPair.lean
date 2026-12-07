import ProvableZdr.Mallocng.Public.ParentOutcome

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word NumDisjoint KeptBytes)
open ProvableZdr.Llama2c.StackWords (slot)
open AllocSlot hiding blk

/-- The block-132 SIMD spill, including the bytes and save slots of all pending calls. -/
structure ParentPair (c : HeapCall) (home : Nat) (d : Call) (H J : HeapState) (n depth : Nat)
    (z : KernelData) : Prop where
  mem : MemoryState c z J
  frame : HeapFrameW c.H (ownWrites c 720) c.call.mem z J
  caller : SlotCaller c z J home
  upper : ParentStackWords c depth d.mem z
  held : ParentHeld H J d.mem z
  saves : SavedWords d z
  req : memLoad z (d.rsp-72) 64=BitVec.ofNat 64 n

theorem parent_pair {c home d H sc n depth o J} (p : ParentInput c home d H sc n depth)
    (a : ParentAfterMeta c home d H sc n depth o J) (value : BitVec 128) :
    ParentPair c home d H J n depth (memStore o.store (word o.values 4) value) := by
  let off := entryOffset depth
  have hp := p.publicPre
  have cap : off+184≤stackScratch := by have := p.levels;unfold off entryOffset stackScratch;omega
  have loc {k : Nat} (le : k≤stackScratch) : (c.call.rsp-BitVec.ofNat 64 k).toNat=c.call.rsp.toNat-k :=
    ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans le hp.stack.1)
  have top : word o.values 4=c.call.rsp-BitVec.ofNat 64 (off+88) := by rw [a.sp,p.sp,BitVec.sub_sub,BitVec.ofNat_add];rfl
  have rloc : d.rsp-72=c.call.rsp-BitVec.ofNat 64 (off+72) := by rw [p.sp,BitVec.sub_sub,BitVec.ofNat_add];rfl
  have sub : Within (word o.values 4,16) (scratchBase c,stackScratch) := top ▸ stack_within hp (by omega) (by omega)
  have wr := a.caller.write.sub sub.1 sub.2
  have edit := KeptBytes.store o.store (word o.values 4) value
  have valid : HeapInv c.E (memStore o.store (word o.values 4) value) J :=
    ⟨a.mem.inv.1,a.mem.inv.2.1.frame a.mem.inj edit (by
      intro w hw;obtain rfl := List.mem_singleton.mp hw;exact ⟨wr.1,inner_fields hp a.mem a.caller sub⟩),a.mem.inv.2.2.of_kept edit⟩
  have fits : off+96+amDepth≤720 := ScratchDepth.malloc_meta_scratch_le p.levels
  have physical (w : ProvableZdr.Llama2c.Range) (hw : w∈[(word o.values 4,16)]) : ScratchDepth.SlotStore c J off w := by
    obtain rfl := List.mem_singleton.mp hw
    exact .inl ⟨off+88,by omega,by change off+16≤off+88;omega,top⟩
  have sites w hw : ParentWrite c J depth w := (physical w hw).wide
  obtain ⟨after,caller⟩ := inner_store_frame hp a.mem a.caller edit (fun w hw => ParentWrite.inner p.positive (sites w hw))
    valid rfl rfl rfl
  have up : ParentStackWords c depth o.store (memStore o.store (word o.values 4) value) :=
    parent_upper_kept hp a.mem a.caller (by change off≤stackScratch;omega) edit sites
  refine ⟨after,ScratchDepth.slot_stores_frame hp a.mem a.caller a.frame edit physical rfl,caller,fun hk hn => (up hk hn).trans (a.upper hk hn),?_,a.saves.kept edit ?_,?_⟩
  · intro addr issued unused
    obtain ⟨hi,hu,links⟩ := a.held addr issued unused
    have original := hi
    obtain ⟨A,ha,i,hj,e,_⟩ := hi
    obtain ⟨r,hr,_,inside,lim⟩ := a.mem.inv.1.layout.slot_region (show AreaSlot J addr from ⟨A,ha,i,hj,e⟩)
    have field := (show Within (addr,16) (addr,metaBytes) from ⟨Nat.le_refl _,by dsimp [metaBytes];omega⟩).trans inside
    refine ⟨original,hu,(edit.load_disj a.mem.inj (Nat.le_trans field.2 lim) ?_).trans links⟩
    intro w hw;obtain rfl := List.mem_singleton.mp hw
    exact ⟨wr.1,NumDisjoint.within field (show Within (word o.values 4,16) (scratchBase c,stackScratch+8) from
      ⟨sub.1,Nat.le_trans sub.2 (by dsimp only;omega)⟩) (a.caller.stackRegions r hr)⟩
  · intro i w hw;obtain rfl := List.mem_singleton.mp hw
    apply a.mem.inj.apart (a.saves.rd i).1 wr.1
    right;change (word o.values 4).toNat+16≤(slot d i).toNat
    rw [top,loc (by omega),slot,p.sp,BitVec.sub_sub,←BitVec.ofNat_add,loc (by have := i.isLt;change off+8*i.val≤stackScratch;omega)]
    have := hp.stack.1;have := i.isLt;change _≤_-(off+8*i.val);omega
  · apply Eq.trans (edit.load_disj a.mem.inj (a:=d.rsp-72) (n:=64) ?_ ?_) a.req
    · rw [rloc,loc (by omega)]
      have := hp.ret.1.1;have := hp.stack.1;omega
    · intro w hw;obtain rfl := List.mem_singleton.mp hw;refine ⟨wr.1,.inr ?_⟩
      dsimp only;rw [rloc,top,loc (by omega),loc (by omega)];have := hp.stack.1;omega

/-- The metadata refusal executes the zero spill and the real 32-step epilogue. -/
theorem parent_meta_refused_at_depth {c home d H sc n depth o J} (p : ParentInput c home d H sc n depth)
    (a : ParentAfterMeta c home d H sc n depth o J) (fail : word o.values 0=0) :
    ∃ out, ProvableZdr.Llama2c.ExecWithin image 32 (AllocSlot.blk 132 Fn.alloc_slot.b132 o.values o.store []) out ∧
      ParentOutput c home d H sc n depth out J ∧ HeapFrameW c.H (ownWrites c 720) c.call.mem out.store J := by
  have top : word o.values 4=c.call.rsp-BitVec.ofNat 64 (entryOffset depth+88) := by
    rw [a.sp,p.sp,BitVec.sub_sub,BitVec.ofNat_add];rfl
  have sub : Within (word o.values 4,16) (scratchBase c,stackScratch) := top ▸
    stack_within p.publicPre (by omega) (by have := p.levels;unfold entryOffset stackScratch;omega)
  obtain ⟨out,run,ret,neg,flag,eq,_⟩ := meta_failure_return d o.values o.store fail a.mem.inv a.mem.inj a.sp
    p.stack.depth p.stack.align (a.caller.write.sub sub.1 sub.2) (inner_fields p.publicPre a.mem a.caller sub) a.saves p.ret a.control
  have after := parent_pair p a 0
  rw [←eq] at after
  exact ⟨out,run,⟨ret,(congrArg (Value.get 1) flag).trans a.df,after.mem,after.caller,after.upper,after.held,
    a.smaller,a.vacancies,a.init,.refused (I:=J) a.pages rfl,.inl (by rw [neg];decide)⟩,after.frame⟩

theorem parent_meta_refused {c home d H sc n depth o J} (p : ParentInput c home d H sc n depth)
    (a : ParentAfterMeta c home d H sc n depth o J) (fail : word o.values 0=0) :
    ∃ out, ProvableZdr.Llama2c.ExecWithin image 32 (AllocSlot.blk 132 Fn.alloc_slot.b132 o.values o.store []) out ∧
      ParentOutput c home d H sc n depth out J := by
  obtain ⟨out,run,result,_⟩ := parent_meta_refused_at_depth p a fail
  exact ⟨out,run,result⟩

end ProvableZdr.Mallocng.Malloc.Public
