import ProvableZdr.Mallocng.Public.WarmStores
import ProvableZdr.Mallocng.ScratchDepth.SlotTail

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word NumDisjoint ExecWithin savedControls)
open AllocSlot hiding blk

/-- At the recursive call instruction the parent has an available bit. Execute
its real frame and retain the concrete memory for the child publication. -/
theorem warm_parent_result_at_depth {c sc d start m H p n} (hp : HeapPre c c.call.args c.call.mem)
    (h : Issued c sc d start m H) (v : Regs) (member : p∈H.metas)
    (active : H.active p.sc=p.addr) (nz : p.avail≠0) (choices : p.sc=15 ∨ p.sc=19 ∨ p.sc=23)
    (larger : sc<p.sc) (countEq : n=groupCount sc (useAt m sc))
    (nested : 16*unitsAt m sc+16≤2048) (positive : 0<n) (count : n≤32) (fit : 16+16*sizeClass sc*n≤16*sizeClass p.sc)
    (arg : word v 7=BitVec.ofNat 64 p.sc) (r2 : word v 2=BitVec.ofNat 64 n) (r3 : word v 3=BitVec.ofNat 64 n)
    (same : ∀ i (hi : i<Reg.count), i∈[4,5,12,13,14,15,22,39,53] → v[i]=start[i]) :
    ∃ result, ExecWithin image 633 (AllocSlot.blk 101 Fn.alloc_slot.b101 v m []) result ∧
      ∃ J, Slot19State c result.values result.store J sc ∧ HeapFrameW c.H (ownWrites c 720) c.call.mem result.store J := by
  let idx := p.avail.ctz.toNat
  let mask := remainingAvail p
  let g : Meta := {p with avail:=mask}
  let P := H.updMetas (setAvail p.addr mask)
  have keep (j : Nat) (hj : j<Reg.count := by decide) (mem : j∈[4,5,12,13,14,15,22,39,53] := by decide) := same j hj mem
  have kv (j : Nat) (hj : j<Reg.count := by decide) (mem : j∈[4,5,12,13,14,15,22,39,53] := by decide) :
      word v j hj=word start j hj := congrArg (Value.get 64) (keep j hj mem)
  have sp := kv 4
  have ctrl : savedControls v=savedControls d.args := by rw [←h.control]; unfold savedControls; rw [keep 53,keep 39]
  have site := sp ▸ h.site
  have pcls : p.sc<24 := by rcases choices with e|e|e <;> omega
  have ordinary := (h.memory.inv.1.classBounds p member (by omega)).regular_of_lt24 pcls
  have stride : p.stride=16*sizeClass p.sc := by rw [Meta.stride,ite_eq_right ordinary]
  have orig : word v 4=c.call.rsp-168 := by rw [sp,h.sp,h.input.rsp,BitVec.sub_sub]; rfl
  obtain ⟨u,o,regs,run,returned,mem,output,df,after⟩ := recursive_available v [] p member active nz (by omega) arg
    h.memory.inv h.memory.inj hp.code site
  let child : Call := ⟨u,nestedCallMem v m⟩
  change o.store=availOutput child p at mem
  have live := recursiveAvail_live d v u h.memory.inv h.memory.inj member h.issued h.unused site regs h.stack (sp.trans h.sp)
    h.innerSaves (sp ▸ h.pair) h.nullLinks
  rw [←mem] at live
  change HeapInv c.E o.store P at after
  obtain ⟨W,kb,sites⟩ := warm_call_stores_at_depth h.memory.inv.1 member orig regs
  obtain ⟨memP,callerP⟩ := inner_store_frame hp h.memory h.caller (mem ▸ kb) (fun w hw => (sites w hw).wide) after rfl rfl rfl
  have own : g∈P.metas := by simpa [g,P,mask,setAvail] using (mem_updMetas (Φ:=setAvail p.addr mask) member)
  obtain ⟨_,ix,free,vac⟩ := available_index h.memory.inv.1 member nz
  have bit : mask.getLsbD idx=false := by
    unfold mask remainingAvail idx;rw [clearLow_eq _ nz];simp [BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_twoPow]
  have untouched : word start 5∉P.metaAddrs++P.freeAddrs := by
    change word start 5∉(H.updMetas (setAvail p.addr mask)).metaAddrs++H.freeAddrs
    rw [HeapLayout.metaAddrs_updMetas (setAvail_shape _ _)];exact h.unused
  have stack : SlotStack d P := {h.stack with regions := h.stack.regions}
  obtain ⟨_,newStack,k3,k5,k12,k13,k14,k15,kctl⟩ := returned
  have rsp : word o.values 4=word v 4 := by change word o.values 4=word u 4+8 at newStack;rw [newStack,regs.rsp];bv_omega
  have ctlU : savedControls u=savedControls v := by unfold savedControls;rw [regs.kept 53,regs.kept 39] <;> decide
  have cAt : memLoad o.store (word o.values 4+16) 32=BitVec.ofNat 32 p.sc := by
    rw [rsp,live.cls,arg,BitVec.setWidth_ofNat_of_le (by decide : 32≤64)]
  have id : (word o.values 0).setWidth 32=BitVec.ofNat 32 idx := by rw [output,BitVec.setWidth_ofNat_of_le (by decide : 32≤64)]
  have local32 : Within (word v 4,32) (recursiveWindow (word v 4)) := by
    have low := site.window.words.1
    have depth := site.depth
    have part : Within (word v 4,32) (word v 4-8,40) := by constructor <;> dsimp only <;> omega
    exact part.trans site.inside
  have cls := (h.input.chosen.fits h.input.small).1
  have vacant : ∀ t∈P.slots, g.addr=t.owner → idx≠t.idx := fun t ht e ne => vac t ht e.symm ne.symm
  obtain ⟨result,rest,ok,outmem,index,flag,heap,member',head,vacant',allocs,_,_,_⟩ :=
    recursive_success_return (H:=P) (p:=g) d o.values (word start 5) idx sc n after live.inj hp.code own ix choices ordinary bit free larger
      cls positive count (stride ▸ fit) vacant h.issued untouched h.empty active id cAt
      (rsp ▸ live.cntR) (rsp ▸ live.cnt.trans r2) (k3.trans ((regs.word 3).trans r3))
      (k5.trans ((regs.word 5).trans (kv 5))) (k12.trans ((regs.word 12).trans ((kv 12).trans h.class12)))
      (k13.trans ((regs.word 13).trans ((kv 13).trans h.stride))) (k14.trans ((regs.word 14).trans ((kv 14).trans h.class14)))
      (k15.trans ((regs.word 15).trans ((kv 15).trans h.ctx))) (rsp ▸ live.clsR) (rsp ▸ live.clsW) live.zero
      (rsp ▸ live.pair) (rsp ▸ live.pairR) (rsp ▸ site.align) (rsp ▸ site.window.low)
      (rsp ▸ NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ local32 site.ctx)
      (fun r hr => rsp ▸ NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ local32 (site.regions r hr))
      (fun f hf => rsp ▸ NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ local32 (site.statics f hf))
      stack live.saved (rsp.trans (sp.trans h.sp)) h.input.ret (kctl.trans (ctlU.trans ctrl))
  obtain ⟨mem',caller',chosen,publish⟩ := warm_publish_frame_at_depth hp h.input memP callerP (rsp.trans orig) own ix choices stride
    bit free vacant h.issued positive count (stride ▸ fit) result outmem index heap member' head vacant' allocs
  have dir := (congrArg (Value.get 1) (flag.trans (df.trans (keep 22)))).trans h.df
  let slot := parentSlot g idx
  let addr := word start 5
  let m1 := parentHeader (capacityStore o.values o.store g.sc) g idx
  let group := nestedGroup (nestedMark m1 addr slot.ptr slot.hdr) addr slot.ptr sc n
  let J := publishedHeap (P.addSlot (slot.asGroup addr)) group
  have route : Budget.SlotPath sc (request c) c.H J :=
    .nest (usage:=useAt m sc) h.pages cls nested (.reuse (J:=P) rfl) rfl
  have growth (small : request c ≤ 28) : Budget.SmallSuccess c.H J := by
    have prior := Budget.parentSelection_vacancies h.memory.inv.1 member (show 1<p.sc by rcases choices with e|e|e <;> omega) mask
    change Budget.vacancies P=Budget.vacancies H at prior
    have capacity := Budget.piecePublication memP.inv.1 addr slot.ptr sc (useAt m sc)
      (memLoad (nestedMark m1 addr slot.ptr slot.hdr) (slot.ptr+8) 8)
      (piece_class h.input.chosen small) (fun member => untouched (List.mem_append_left _ member)) h.empty
    refine .published ?_
    rw [← h.vacancies,← prior]
    subst n
    exact capacity
  have budget := SlotBudget.success (v:=result.values) h.input route growth heap.1 member'
  exact ⟨result,run.exec rest,_,slot19_of_return hp h.input ok dir mem' caller' budget (.inr chosen),
    publish (ScratchDepth.slot_stores_frame (J:=P) hp h.memory h.caller h.frame (mem ▸ kb) sites rfl)⟩

theorem warm_parent_result {c sc d start m H p n} (hp : HeapPre c c.call.args c.call.mem)
    (h : Issued c sc d start m H) (v : Regs) (member : p∈H.metas)
    (active : H.active p.sc=p.addr) (nz : p.avail≠0) (choices : p.sc=15 ∨ p.sc=19 ∨ p.sc=23)
    (larger : sc<p.sc) (countEq : n=groupCount sc (useAt m sc))
    (nested : 16*unitsAt m sc+16≤2048) (positive : 0<n) (count : n≤32) (fit : 16+16*sizeClass sc*n≤16*sizeClass p.sc)
    (arg : word v 7=BitVec.ofNat 64 p.sc) (r2 : word v 2=BitVec.ofNat 64 n) (r3 : word v 3=BitVec.ofNat 64 n)
    (same : ∀ i (hi : i<Reg.count), i∈[4,5,12,13,14,15,22,39,53] → v[i]=start[i]) :
    ∃ result, ExecWithin image 633 (AllocSlot.blk 101 Fn.alloc_slot.b101 v m []) result ∧
      ∃ J, Slot19State c result.values result.store J sc := by
  obtain ⟨result,run,J,state,_⟩ := warm_parent_result_at_depth hp h v member active nz choices larger countEq
    nested positive count fit arg r2 r3 same
  exact ⟨result,run,J,state⟩

theorem warm_frame_at_depth : WarmFrameFor (ScratchDepth.SlotTailAt 720) := by
  intro c s rs sc d v m H hp before h nested hot
  obtain ⟨p,member,eq,active,nz⟩ := hot
  have cls := (h.input.chosen.fits h.input.small).1
  obtain ⟨choices,larger,fit⟩ := recursiveParent_class cls nested
  obtain ⟨positive,count,_,_⟩ := groupCount_facts sc (useAt m sc) cls
  obtain ⟨w,path,parent,_,_,_,_,_,r2,r3,keep⟩ := nested_group_counts v [] sc cls h.memory.inv.2.1
    h.ctx h.class12 h.class14 h.stride h.requestRead nested
  obtain ⟨out,rest,J,state,frame⟩ := warm_parent_result_at_depth hp h w member active nz (eq ▸ choices) (eq ▸ larger)
    rfl nested positive count (eq ▸ (by simpa only [unitsAt,Nat.mul_assoc,Nat.add_comm] using fit)) (eq ▸ parent) r2 r3 (by
      intro j hj mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      apply keep j hj <;> omega)
  have reps : ∀ r∈rs, SiteReply c.E c.call.mem.current r := by
    cases before with | mk hist _ _ => cases hist with | mk _ _ _ _ _ trace => exact trace
  have tail := Tail.availableParent (p:=p) v (word v 5) sc h.memory.inv h.memory.inj hp.code cls h.issued h.unused
    h.empty member active nz rfl h.class12 h.stride h.class14 h.ctx h.nullLinks h.pair h.site h.stack
    h.innerSaves h.sp h.input.ret h.control nested eq
  refine ScratchDepth.SlotTailAt.ready h.input tail reps ?_
  intro o actual _ _
  obtain ⟨_,_,_,steps,done_⟩ := path.exec rest
  obtain ⟨_,_,_,steps',done'⟩ := actual
  obtain rfl := StepsN.done_unique steps done_ steps' done'
  exact ⟨J,state,frame⟩

theorem warm_frame : WarmFrame := by
  intro c s rs sc d v m H hp before h nested hot
  exact (warm_frame_at_depth hp before h nested hot).forget

end ProvableZdr.Mallocng.Malloc.Public
