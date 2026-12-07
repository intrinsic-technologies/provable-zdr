import ProvableZdr.Mallocng.ScratchDepth.SlotTail
import ProvableZdr.Mallocng.Public.ParentLive
import ProvableZdr.Mallocng.Public.ColdEntry
import ProvableZdr.Mallocng.Public.WarmStores

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word NumDisjoint savedControls)
open AllocSlot hiding blk

/-- The resumed child frame uses the original save slots, which lie in the public scratch. -/
theorem parent_stack_after {c sc d start m H P z} (hp : HeapPre c c.call.args c.call.mem)
    (h : Issued c sc d start m H) (caller : SlotCaller c z P sc) : SlotStack d P := by
  refine {h.stack with regions := ?_}
  intro r hr i
  have k := i.isLt
  have sub := stack_within (i:=80+8*i.val) (n:=8) hp (by omega) (by unfold stackScratch;omega)
  rw [inner_slot_addr h.input]
  exact NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (show Within (c.call.rsp-BitVec.ofNat 64 (80+8*i.val),8) (scratchBase c,stackScratch+8) from ⟨sub.1,Nat.le_trans sub.2 (by dsimp only;omega)⟩) (caller.stackRegions r hr)

/-- The block-102 success edge uses the parent actually selected by the recursive call. -/
theorem parent_selected_tail_with_frame (keepFrame : Bool) {c s rs sc d start m H w u o P}
    (hp : HeapPre c c.call.args c.call.mem) (h : Issued c sc d start m H)
    (nested : 16*unitsAt m sc+16≤2048) (arg : word w 7=BitVec.ofNat 64 (parentClass (unitsAt m sc)))
    (dx : word w 2=BitVec.ofNat 64 (groupCount sc (useAt m sc)))
    (bx : word w 3=BitVec.ofNat 64 (groupCount sc (useAt m sc)))
    (kept : ∀ j (hj : j<Reg.count), j∈[4,5,12,13,14,15,22,39,53] → w[j]=start[j])
    (regs : RecursiveCallRegs w u) (back : (⟨u,nestedCallMem w m⟩ : Call).Returns o)
    (df : o.values[22].get 1=0) (mem : MemoryState c o.store P) (caller : SlotCaller c o.store P sc)
    (live : ParentSpillsLive d m o.store w H (word start 5)) (issued : P.Issued (word start 5))
    (fresh : word start 5 ∉ P.metaAddrs++P.freeAddrs) (empty : P.rings sc=[])
    (chosen : ChosenSlot P (parentClass (unitsAt m sc)) (16*unitsAt m sc+12) o.values)
    (route : Budget.SlotPath (parentClass (unitsAt m sc)) (16*unitsAt m sc+12) H P)
    (unchanged : Budget.vacancies P=Budget.vacancies H)
    (reps : ∀ r∈rs, SiteReply c.E c.call.mem.current r) :
    (keepFrame=true → HeapFrameW c.H (ownWrites c 720) c.call.mem o.store P) →
    ScratchDepth.SlotTailWithFrame keepFrame c s rs (AllocSlot.blk 102 Fn.alloc_slot.b102 o.values o.store (slotFrames s)) := by
  intro prior
  obtain ⟨p,idx,member,active,cls,output,ix,bit,free,vacant,_,_⟩ := chosen
  have keep (j : Nat) (hj : j<Reg.count := by decide) (inList : j∈[4,5,12,13,14,15,22,39,53] := by decide) := kept j hj inList
  have kv (j : Nat) (hj : j<Reg.count := by decide) (inList : j∈[4,5,12,13,14,15,22,39,53] := by decide) := congrArg (Value.get 64) (keep j hj inList)
  have sp : word w 4=word start 4 := kv 4
  have site := sp ▸ h.site
  have ctrl : savedControls w=savedControls d.args := by rw [←h.control];unfold savedControls;rw [keep 53,keep 39]
  have bound := (h.input.chosen.fits h.input.small).1
  obtain ⟨choices,larger,fit⟩ := recursiveParent_class bound nested
  change (parentClass (unitsAt m sc)=15 ∨ parentClass (unitsAt m sc)=19 ∨ parentClass (unitsAt m sc)=23) at choices
  change sc<parentClass (unitsAt m sc) at larger
  change 16*unitsAt m sc+16 ≤ 16*sizeClass (parentClass (unitsAt m sc)) at fit
  rw [←cls] at choices larger fit
  have short : p.sc<24 := by rcases choices with e|e|e <;> omega
  have ordinary := (mem.inv.1.classBounds p member (by omega)).regular_of_lt24 short
  have stride : p.stride=16*sizeClass p.sc := by rw [Meta.stride,ite_eq_right ordinary]
  have fits : 16+16*sizeClass sc*groupCount sc (useAt m sc)≤p.stride := by
    rw [stride];simpa only [unitsAt,Nat.mul_assoc,Nat.add_comm] using fit
  obtain ⟨pos,cnt,_,_⟩ := groupCount_facts sc (useAt m sc) bound
  obtain ⟨_,newStack,k3,k5,k12,k13,k14,k15,kctl⟩ := back
  have rsp : word o.values 4=word w 4 := by change word o.values 4=word u 4+8 at newStack;rw [newStack,regs.rsp];bv_omega
  have top : word o.values 4=c.call.rsp-168 := by rw [rsp,sp,h.sp,h.input.rsp,BitVec.sub_sub];rfl
  have ctlU : savedControls u=savedControls w := by unfold savedControls;rw [regs.kept 53,regs.kept 39] <;> decide
  have cAt : memLoad o.store (word o.values 4+16) 32=BitVec.ofNat 32 p.sc := by
    rw [rsp,live.cls,arg,cls,BitVec.setWidth_ofNat_of_le (by decide : 32≤64)]
  have id : (word o.values 0).setWidth 32=BitVec.ofNat 32 idx := by rw [output,BitVec.setWidth_ofNat_of_le (by decide : 32≤64)]
  have local32 : Within (word w 4,32) (recursiveWindow (word w 4)) := by
    have low := site.window.words.1
    have depth := site.depth
    have part : Within (word w 4,32) (word w 4-8,40) := by constructor <;> dsimp only <;> omega
    exact part.trans site.inside
  have stackPart := stack_within (i:=168) (n:=32) hp (by decide) (by decide)
  have region (r) (hr : r∈P.regions) : NumDisjoint r.range (word o.values 4,32) := by
    rw [top];exact NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩
      (show Within (c.call.rsp-168,32) (scratchBase c,stackScratch+8) from ⟨stackPart.1,Nat.le_trans stackPart.2 (by dsimp only;omega)⟩) (caller.stackRegions r hr)
  refine ScratchDepth.slot_tail_with_frame h.input (.parentSelected o.values (word start 5) idx sc _ mem.inv live.inj hp.code member ix choices ordinary bit free larger
    bound pos cnt fits vacant issued fresh empty (cls ▸ active) id cAt
    (rsp ▸ live.cntR) (rsp ▸ live.cnt.trans dx) (k3.trans ((regs.word 3).trans bx))
    (k5.trans ((regs.word 5).trans (kv 5))) (k12.trans ((regs.word 12).trans ((kv 12).trans h.class12)))
    (k13.trans ((regs.word 13).trans ((kv 13).trans h.stride))) (k14.trans ((regs.word 14).trans ((kv 14).trans h.class14)))
    (k15.trans ((regs.word 15).trans ((kv 15).trans h.ctx))) (rsp ▸ live.clsR) (rsp ▸ live.clsW) live.zero
    (rsp ▸ live.pair) (rsp ▸ live.pairR) (rsp ▸ site.align) (rsp ▸ site.window.low)
    (rsp ▸ NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ local32 site.ctx) region
    (fun f hf => rsp ▸ NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ local32 (site.statics f hf))
    (parent_stack_after hp h caller) live.saved (rsp.trans (sp.trans h.sp)) h.input.ret (kctl.trans (ctlU.trans ctrl))) reps ?_
  rintro result _ returned ⟨outmem,index,flag,heap,member',head,vacant',allocs,_,_,_⟩
  obtain ⟨mem',caller',choice,finish⟩ := warm_publish_frame_at_depth hp h.input mem caller top member ix choices stride
    bit free vacant issued pos cnt fits result outmem index heap member' head vacant' allocs
  have path := Budget.SlotPath.nest (n:=request c) (usage:=useAt m sc) h.pages bound nested route
    (J:=publishedHeap (P.addSlot ((parentSlot p idx).asGroup (word start 5)))
      (nestedGroup (nestedMark (parentHeader (capacityStore o.values o.store p.sc) p idx)
        (word start 5) (parentSlot p idx).ptr (parentSlot p idx).hdr) (word start 5) (parentSlot p idx).ptr sc
        (groupCount sc (useAt m sc)))) rfl
  refine ⟨_,slot19_of_return hp h.input returned ((congrArg (Value.get 1) flag).trans df)
    mem' caller' (SlotBudget.success h.input path ?_ heap.1 member') (.inr choice),fun e => finish (prior e)⟩
  intro small
  apply Budget.SmallSuccess.published
  rw [←h.vacancies,←unchanged]
  apply Budget.piecePublication mem.inv.1 _ _ sc (useAt m sc) _ (piece_class h.input.chosen small)
    (fun member => fresh (List.mem_append_left _ member)) empty

theorem parent_selected_tail {c s rs sc d start m H w u o P}
    (hp : HeapPre c c.call.args c.call.mem) (h : Issued c sc d start m H)
    (nested : 16*unitsAt m sc+16≤2048) (arg : word w 7=BitVec.ofNat 64 (parentClass (unitsAt m sc)))
    (dx : word w 2=BitVec.ofNat 64 (groupCount sc (useAt m sc)))
    (bx : word w 3=BitVec.ofNat 64 (groupCount sc (useAt m sc)))
    (kept : ∀ j (hj : j<Reg.count), j∈[4,5,12,13,14,15,22,39,53] → w[j]=start[j])
    (regs : RecursiveCallRegs w u) (back : (⟨u,nestedCallMem w m⟩ : Call).Returns o)
    (df : o.values[22].get 1=0) (mem : MemoryState c o.store P) (caller : SlotCaller c o.store P sc)
    (live : ParentSpillsLive d m o.store w H (word start 5)) (issued : P.Issued (word start 5))
    (fresh : word start 5 ∉ P.metaAddrs++P.freeAddrs) (empty : P.rings sc=[])
    (chosen : ChosenSlot P (parentClass (unitsAt m sc)) (16*unitsAt m sc+12) o.values)
    (route : Budget.SlotPath (parentClass (unitsAt m sc)) (16*unitsAt m sc+12) H P)
    (unchanged : Budget.vacancies P=Budget.vacancies H)
    (reps : ∀ r∈rs, SiteReply c.E c.call.mem.current r) :
    SlotTail c s rs (AllocSlot.blk 102 Fn.alloc_slot.b102 o.values o.store (slotFrames s)) :=
  parent_selected_tail_with_frame false hp h nested arg dx bx kept regs back df mem caller live issued fresh empty chosen route unchanged reps (by simp)

end ProvableZdr.Mallocng.Malloc.Public
