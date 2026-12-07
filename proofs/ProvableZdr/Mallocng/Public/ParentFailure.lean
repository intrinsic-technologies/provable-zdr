import ProvableZdr.Mallocng.ScratchDepth.RecycleFrame
import ProvableZdr.Mallocng.ScratchDepth.SlotTail
import ProvableZdr.Mallocng.Public.ParentResume
import ProvableZdr.Mallocng.Public.GroupResult

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word NumDisjoint savedControls)
open AllocSlot hiding blk

/-- A negative parent index recycles the waiting child slot and charges the actual recursive prefix. -/
theorem parent_failed_tail_with_frame (keepFrame : Bool) {c s rs sc d start m H w u o P}
    (hp : HeapPre c c.call.args c.call.mem) (h : Issued c sc d start m H)
    (nested : 16*unitsAt m sc+16≤2048)
    (kept : ∀ j (hj : j<Reg.count), j∈[4,5,12,13,14,15,22,39,53] → w[j]=start[j])
    (regs : RecursiveCallRegs w u) (back : (⟨u,nestedCallMem w m⟩ : Call).Returns o)
    (df : o.values[22].get 1=0) (mem : MemoryState c o.store P) (caller : SlotCaller c o.store P sc)
    (live : ParentSpillsLive d m o.store w H (word start 5)) (issued : P.Issued (word start 5))
    (fresh : word start 5 ∉ P.metaAddrs++P.freeAddrs) (init : P.ctx.initDone=1)
    (negative : ((word o.values 0).setWidth 32).msb=true)
    (route : Budget.SlotPath (parentClass (unitsAt m sc)) (16*unitsAt m sc+12) H P)
    (reps : ∀ r∈rs, SiteReply c.E c.call.mem.current r) :
    (keepFrame=true → HeapFrameW c.H (ownWrites c 720) c.call.mem o.store P) →
    ScratchDepth.SlotTailWithFrame keepFrame c s rs (AllocSlot.blk 102 Fn.alloc_slot.b102 o.values o.store (slotFrames s)) := by
  intro prior
  have keep (j : Nat) (hj : j<Reg.count := by decide) (inList : j∈[4,5,12,13,14,15,22,39,53] := by decide) := kept j hj inList
  have sp : word w 4=word start 4 := congrArg (Value.get 64) (keep 4)
  have site := sp ▸ h.site
  obtain ⟨_,newStack,_,k5,_,_,_,_,ctl⟩ := back
  have rsp : word o.values 4=word w 4 := by change word o.values 4=word u 4+8 at newStack;rw [newStack,regs.rsp];bv_omega
  have top : word o.values 4=c.call.rsp-168 := by rw [rsp,sp,h.sp,h.input.rsp,BitVec.sub_sub];rfl
  have ctlU : savedControls u=savedControls w := by unfold savedControls;rw [regs.kept 53,regs.kept 39] <;> decide
  have ctrl : savedControls w=savedControls d.args := by rw [←h.control];unfold savedControls;rw [keep 53,keep 39]
  have stackPart := stack_within (i:=168) (n:=16) hp (by decide) (by decide)
  have region (r) (hr : r∈P.regions) : NumDisjoint (word o.values 4,16) r.range := by
    rw [top];exact NumDisjoint.within (show Within (c.call.rsp-168,16) (scratchBase c,stackScratch+8) from
      ⟨stackPart.1,Nat.le_trans stackPart.2 (by dsimp only;omega)⟩) ⟨Nat.le_refl _,Nat.le_refl _⟩ (caller.stackRegions r hr).symm
  refine ScratchDepth.slot_tail_with_frame h.input (.parentFailed o.values mem.inv live.inj hp.code issued fresh negative
    (k5.trans ((regs.word 5).trans (congrArg (Value.get 64) (keep 5)))) (rsp ▸ live.clsR)
    (rsp ▸ live.cntR) (rsp ▸ live.pairR) (rsp ▸ site.align) (rsp ▸ live.pair) region
    (parent_stack_after hp h caller) live.saved (rsp.trans (sp.trans h.sp)) h.input.ret (ctl.trans (ctlU.trans ctrl))) reps ?_
  rintro out _ ret ⟨ax,flag,stores,inv,allocs,pages,_⟩
  obtain ⟨fr,after⟩ := inner_store_frame hp mem caller (stores ▸ recycle_kept o.store P (word start 5))
    (fun _ hw => recycle_site mem.inv.1 issued hw) inv (by rw [freeQueue_eq]) allocs (by rw [freeQueue_eq])
  have bound := (h.input.chosen.fits h.input.small).1
  have path := Budget.SlotPath.nest (n:=request c) (usage:=useAt m sc) h.pages bound nested route pages
  have neg : ((word out.values 0).setWidth 32).msb=true := by rw [ax];decide
  have budget : SlotBudget c (freeQueue P (word start 5)) out.values :=
    ⟨⟨Budget.slotNeed path h.input.chosen h.input.small,fun zero => by rw [freeQueue_eq] at zero; simp [init] at zero⟩,
      fun clear => by simp [neg] at clear⟩
  exact ⟨_,slot19_of_return hp h.input ret ((congrArg (Value.get 1) flag).trans df) fr after budget (.inl neg),
    fun e => ScratchDepth.recycle_frame hp mem caller (prior e) issued stores⟩

theorem parent_failed_tail {c s rs sc d start m H w u o P}
    (hp : HeapPre c c.call.args c.call.mem) (h : Issued c sc d start m H)
    (nested : 16*unitsAt m sc+16≤2048)
    (kept : ∀ j (hj : j<Reg.count), j∈[4,5,12,13,14,15,22,39,53] → w[j]=start[j])
    (regs : RecursiveCallRegs w u) (back : (⟨u,nestedCallMem w m⟩ : Call).Returns o)
    (df : o.values[22].get 1=0) (mem : MemoryState c o.store P) (caller : SlotCaller c o.store P sc)
    (live : ParentSpillsLive d m o.store w H (word start 5)) (issued : P.Issued (word start 5))
    (fresh : word start 5 ∉ P.metaAddrs++P.freeAddrs) (init : P.ctx.initDone=1)
    (negative : ((word o.values 0).setWidth 32).msb=true)
    (route : Budget.SlotPath (parentClass (unitsAt m sc)) (16*unitsAt m sc+12) H P)
    (reps : ∀ r∈rs, SiteReply c.E c.call.mem.current r) :
    SlotTail c s rs (AllocSlot.blk 102 Fn.alloc_slot.b102 o.values o.store (slotFrames s)) :=
  parent_failed_tail_with_frame false hp h nested kept regs back df mem caller live issued fresh init negative route reps (by simp)

end ProvableZdr.Mallocng.Malloc.Public
