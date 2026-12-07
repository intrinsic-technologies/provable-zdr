import ProvableZdr.Mallocng.Public.Group
import ProvableZdr.Mallocng.Public.MapMemory
import ProvableZdr.Mallocng.Public.WarmStores
import ProvableZdr.Mallocng.ScratchDepth.MappedCuts

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word savedControls NumDisjoint)
open ProvableZdr.Llama2c.Musl.Mman
open AllocSlot hiding blk

/-- The wrapper returns either the original region list or a fresh group region,
and both alternatives retain the two stack frames and the zero metadata links. -/
theorem group_output {c s rs sc d start m H w z u o zs}
    (hp : HeapPre c c.call.args c.call.mem)
    (site : Group65 c s rs (AllocSlot.blk 65 Fn.alloc_slot.b65 w z (slotFrames s)))
    (h : Issued c sc d start m H) (state : CounterState c.E H m z)
    (regs : mapCalleeRegs w=mapCalleeRegs start) (entry : MmapCallRegs w u)
    (post : mmapSpec.post ⟨u,mmapCallMem w z⟩ o zs) :
    ∃ extra, MapLayout (mmapCallMem w z) (word o.values 0) (word start 5) (LinuxUser.Syscalls.Memory.Range.pageCount (word w 10)) extra ∧
      MapZeros o.store extra ∧ MapMemory c sc d (mapHeap H extra) (word start 5) o.store := by
  obtain ⟨old,W⟩ := group_entry_memory hp h state regs entry
  have pre := group_map_input hp site u entry
  obtain ⟨extra,eff⟩ := group_wrapper_effect (word start 5) pre old.mem.inv old.mem.sys old.mem.inj hp.code entry.args
    (by rw [W];intro w hw;exact group_write_fields hp old.mem old.caller hw) post
  rw [W] at eff
  exact ⟨extra,eff.layout,eff.zeros,group_memory_after hp h.input old h.issued eff⟩

theorem recycle_heap_site {c : HeapCall} {H a w} (wf : HeapWF c.E H) (issued : H.Issued a) (hw : w∈recycleWrites H a) :
    Within w (ctxAddr,ctxSize) ∨ Free.MetaWrite H w := by
  rcases recycleWrites_scope wf issued hw with rfl|⟨r,hr,kind,sub⟩
  · exact .inl (by unfold Within;decide)
  · refine .inr ⟨⟨r,hr,by rw [kind];rfl,sub⟩,?_⟩
    intro x hx
    obtain ⟨t,ht,⟨_,grp⟩,lo,hi⟩ := wf.allocsGroup x hx
    have ne : t≠r := by intro e;rw [e,kind] at grp;cases grp
    exact NumDisjoint.within ⟨lo,hi⟩ sub (wf.layout.regions_disjoint ht hr ne)

theorem recycle_site {c H a w} (wf : HeapWF c.E H) (issued : H.Issued a) (hw : w∈recycleWrites H a) :
    InnerWrite c H w :=
  .inr (recycle_heap_site (c:=c) wf issued hw)

theorem group_failed_at_depth_owner {c s rs v m} (hp : HeapPre c c.call.args c.call.mem)
    (cut : Group66 c s rs (AllocSlot.blk 66 Fn.alloc_slot.b66 v m (slotFrames s))) (fail : word v 0=BitVec.allOnes 64) :
    ScratchDepth.MappedTail c s rs (AllocSlot.blk 66 Fn.alloc_slot.b66 v m (slotFrames s)) := by
  cases cut with
  | @returned rs zs w z u o before enter post effect df reps =>
    cases before with
    | @mk sc d start m H w z planned source h large path regs req state counts plan =>
      have here := Group65.mk source h large path regs req state counts plan
      obtain ⟨extra,layout,_,mem⟩ := group_output hp here h state regs enter post
      have noRegion : extra=[] := by
        rcases layout with ⟨_,e⟩|⟨place,_⟩
        · exact e
        · have bound := place.ceiling
          rw [fail] at bound
          exact False.elim ((by decide : ¬(BitVec.allOnes 64).toNat≤AddressSpace.userAddressLimit)
            (Nat.le_trans (Nat.le_add_right _ _) bound))
      have orig : mapHeap H extra=H := by simp [mapHeap,noRegion]
      rw [orig] at mem
      have ret : (⟨u,mmapCallMem w z⟩ : Call).Returns o := by
        rcases post with ⟨_,_,_,_,_,_,_,_,_,_,ret,_⟩|⟨_,_,ret,_⟩ <;> exact ret
      obtain ⟨_,retSp,_,bp,_,_,_,_,ctl⟩ := ret
      simp only [mapCalleeRegs,List.cons.injEq,and_true] at regs
      have sp : word o.values 4=word start 4 := by
        change word o.values 4=word u 4+8 at retSp
        rw [retSp,enter.rsp];exact (by bv_omega : word w 4-8+8=word w 4).trans (congrArg (Value.get 64) regs.1)
      have top : word o.values 4=c.call.rsp-168 := by rw [sp,h.sp,h.input.rsp,BitVec.sub_sub];rfl
      have len : word o.values 4+16=c.call.rsp-152 := by rw [top];bv_omega
      have read := stack_within (i:=168) (n:=16) hp (by decide) (by decide)
      have read8 := stack_within (i:=152) (n:=8) hp (by decide) (by decide)
      have ctrl : savedControls u=savedControls start := by
        unfold savedControls
        rw [enter.kept 53 (by decide) (by decide),enter.kept 39 (by decide) (by decide),regs.2.2.2.2.2.2.2.2,regs.2.2.2.2.2.2.2.1]
      have ptr := bp.trans ((congrArg (Value.get 64) (enter.kept 5 (by decide) (by decide))).trans (congrArg (Value.get 64) regs.2.1))
      have apart (r) (hr : r∈H.regions) : NumDisjoint (word o.values 4,16) r.range := by
        rw [top];exact NumDisjoint.within (show Within (c.call.rsp-168,16) (scratchBase c,stackScratch+8) from ⟨read.1,Nat.le_trans read.2 (by dsimp only;omega)⟩) ⟨Nat.le_refl _,Nat.le_refl _⟩ (mem.caller.stackRegions r hr).symm
      refine .ready h.input (.mapFailed o.values mem.mem.inv mem.mem.inj hp.code h.issued h.unused fail ptr
        (len ▸ mem.caller.read.sub read8.1 read8.2) (top ▸ mem.caller.read.sub read.1 read.2) (sp ▸ h.site.align)
        (top ▸ mem.pair) apart h.stack mem.saves (sp.trans h.sp) h.input.ret (ctl.trans (ctrl.trans h.control))) reps ?_
      rintro out _ returns ⟨ax,flag,stores,inv,allocs,_,_⟩
      obtain ⟨fr,caller⟩ := inner_store_frame hp mem.mem mem.caller (stores ▸ recycle_kept o.store H (word start 5))
        (fun _ hw => recycle_site mem.mem.inv.1 h.issued hw) inv (by rw [freeQueue_eq]) allocs (by rw [freeQueue_eq])
      have wide := ScratchDepth.same_stack_within hp.stack.1 (by decide : 720≤stackScratch) 0
      have tight := ScratchDepth.bounded_stores (J:=freeQueue H (word start 5)) mem.frame
        (stores ▸ recycle_kept o.store H (word start 5)) mem.mem.inj mem.mem.sys mem.mem.inv
        (hp.code ▸ mem.caller.write.sub wide.1 wide.2) (by rw [freeQueue_eq])
        (fun _ hw => .inr (recycle_heap_site (c:=c) mem.mem.inv.1 h.issued hw))
      exact ⟨_,slot19_of_return hp h.input returns ((congrArg (Value.get 1) (flag.trans (df.trans regs.2.2.2.2.2.2.1))).trans h.df)
        fr caller (.failed h.input (by rw [freeQueue_eq]; exact h.pages) (by rw [freeQueue_eq]; exact h.init)
          (by rw [ax]; decide)) (.inl (by rw [ax];decide)),tight,fun pos => False.elim (pos (by rw [ax]; decide))⟩

theorem group_failed_at_depth {c s rs v m} (hp : HeapPre c c.call.args c.call.mem)
    (cut : Group66 c s rs (AllocSlot.blk 66 Fn.alloc_slot.b66 v m (slotFrames s))) (fail : word v 0=BitVec.allOnes 64) :
    ScratchDepth.SlotTailAt 720 c s rs (AllocSlot.blk 66 Fn.alloc_slot.b66 v m (slotFrames s)) :=
  (group_failed_at_depth_owner hp cut fail).forget

theorem group_failed {c s rs v m} (hp : HeapPre c c.call.args c.call.mem)
    (cut : Group66 c s rs (AllocSlot.blk 66 Fn.alloc_slot.b66 v m (slotFrames s))) (fail : word v 0=BitVec.allOnes 64) :
    SlotTail c s rs (AllocSlot.blk 66 Fn.alloc_slot.b66 v m (slotFrames s)) :=
  (group_failed_at_depth hp cut fail).forget

end ProvableZdr.Mallocng.Malloc.Public
