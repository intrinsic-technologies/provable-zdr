import ProvableZdr.Mallocng.ScratchDepth.RecycleFrame
import ProvableZdr.Mallocng.Public.ParentChildFrame
import ProvableZdr.Mallocng.Public.ParentNestedPublish

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word Range NumDisjoint savedControls ExecWithin)
open AllocSlot hiding blk

/-- Restore the caller at block 102 after an arbitrary recursive parent return. -/
theorem parent_child_result_at_depth {c home d H I P sc n depth start m w u o} (p0 : ParentInput c home d H sc n depth)
    (h : ParentIssued c home d H I sc n depth start m) (nested : 16*unitsAt m sc+16≤2048)
    (b : ParentBranch m sc start w) (regs : RecursiveCallRegs w u)
    (entry : ParentChildEntry c home d H I sc depth start w u m)
    (child : ParentOutput c home ⟨u,nestedCallMem w m⟩ I (parentClass (unitsAt m sc)) (16*unitsAt m sc+12) (depth+1) o P) :
    ∃ out J, ExecWithin image 550 (AllocSlot.blk 102 Fn.alloc_slot.b102 o.values o.store []) out ∧
      ParentOutput c home d H sc n depth out J ∧
      (HeapFrameW c.H (ownWrites c 720) c.call.mem o.store P → HeapFrameW c.H (ownWrites c 720) c.call.mem out.store J) := by
  have hp := p0.publicPre
  have mem := child.mem
  have back := child.returns
  obtain ⟨live,upper,held⟩ := parent_child_frame p0 h b entry child
  obtain ⟨issued,fresh,_⟩ := child.held _ h.issued h.unlisted
  have bound := (p0.classOf.fits p0.small).1
  obtain ⟨choices,larger,fit⟩ := recursiveParent_class bound nested
  change (parentClass (unitsAt m sc)=15 ∨ parentClass (unitsAt m sc)=19 ∨ parentClass (unitsAt m sc)=23) at choices
  change sc<parentClass (unitsAt m sc) at larger
  change 16*unitsAt m sc+16 ≤ 16*sizeClass (parentClass (unitsAt m sc)) at fit
  have empty : P.rings sc=[] := (child.smaller sc larger).trans h.empty
  have smaller (i) (le : i<sc) := (child.smaller i (Nat.lt_trans le larger)).trans (h.smaller i le)
  have vacancies := child.vacancies.trans h.vacancies
  have keep (j : Nat) (hj : j<Reg.count := by decide) (inList : j∈[4,5,12,13,14,15,22,39,53] := by decide) := b.kept j hj inList
  have kv (j : Nat) (hj : j<Reg.count := by decide) (inList : j∈[4,5,12,13,14,15,22,39,53] := by decide) := congrArg (Value.get 64) (keep j hj inList)
  have sp : word w 4=word start 4 := kv 4
  obtain ⟨stack,site⟩ := parent_stack_at p0 child.caller (sp.trans h.sp)
  have ctrl : savedControls w=savedControls d.args := by rw [←h.control];unfold savedControls;rw [keep 53,keep 39]
  obtain ⟨_,newStack,k3,k5,k12,k13,k14,k15,kctl⟩ := back
  have rsp : word o.values 4=word w 4 := by change word o.values 4=word u 4+8 at newStack;rw [newStack,regs.rsp];bv_omega
  have ctlU : savedControls u=savedControls w := by unfold savedControls;rw [regs.kept 53,regs.kept 39] <;> decide
  have localSpan (sz : Nat) (width : sz≤32) : Within (word w 4,sz) (recursiveWindow (word w 4)) := by
    apply Within.trans _ site.inside
    have low := site.window.words.1
    constructor <;> dsimp only <;> omega
  have region (r) (hr : r∈P.regions) (sz : Nat) (width : sz≤32) : NumDisjoint r.range (word o.values 4,sz) := by
    rw [rsp];exact NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (localSpan sz width) (site.regions r hr)
  rcases child.index with negative|chosen
  · have tail := Tail.parentFailed (c:=d) o.values mem.inv live.inj hp.code issued fresh negative
      (k5.trans ((regs.word 5).trans (kv 5))) (rsp ▸ live.clsR) (rsp ▸ live.cntR) (rsp ▸ live.pairR)
      (rsp ▸ site.align) (rsp ▸ live.pair) (fun r hr => (region r hr 16 (by decide)).symm)
      stack live.saved (rsp.trans (sp.trans h.sp)) p0.ret (kctl.trans (ctlU.trans ctrl))
    obtain ⟨out,run,ret,ax,flag,stores,inv,_,pages,_⟩ := tail.run
    exact ⟨out,_,run.mono (by decide),parent_recycle_output p0 mem child.caller upper held h.older issued
      smaller vacancies child.init (.nest (usage:=useAt m sc) h.pages bound nested child.path pages)
      ret ((congrArg (Value.get 1) flag).trans child.df) ax stores inv, fun frame => ScratchDepth.recycle_frame hp mem child.caller frame issued stores⟩
  · obtain ⟨p,idx,member,active,cls,output,ix,bit,free,vacant,_,_⟩ := chosen
    rw [←cls] at choices larger fit
    have short : p.sc<24 := by rcases choices with e|e|e <;> omega
    have ordinary := (mem.inv.1.classBounds p member (by omega)).regular_of_lt24 short
    have stride : p.stride=16*sizeClass p.sc := by rw [Meta.stride,ite_eq_right ordinary]
    have fits : 16+16*sizeClass sc*groupCount sc (useAt m sc)≤p.stride := by
      rw [stride];simpa only [unitsAt,Nat.mul_assoc,Nat.add_comm] using fit
    obtain ⟨pos,cnt,_,_⟩ := groupCount_facts sc (useAt m sc) bound
    have cAt : memLoad o.store (word o.values 4+16) 32=BitVec.ofNat 32 p.sc := by
      rw [rsp,live.cls,b.parent,cls,BitVec.setWidth_ofNat_of_le (by decide : 32≤64)]
    have id : (word o.values 0).setWidth 32=BitVec.ofNat 32 idx := by rw [output,BitVec.setWidth_ofNat_of_le (by decide : 32≤64)]
    have tail := Tail.parentSelected (c:=d) o.values (word start 5) idx sc _ mem.inv live.inj hp.code member ix choices ordinary bit free larger
      bound pos cnt fits vacant issued fresh empty (cls ▸ active) id cAt
      (rsp ▸ live.cntR) (rsp ▸ live.cnt.trans b.count) (k3.trans ((regs.word 3).trans b.savedCount))
      (k5.trans ((regs.word 5).trans (kv 5))) (k12.trans ((regs.word 12).trans ((kv 12).trans h.class12)))
      (k13.trans ((regs.word 13).trans ((kv 13).trans h.stride))) (k14.trans ((regs.word 14).trans ((kv 14).trans h.class14)))
      (k15.trans ((regs.word 15).trans ((kv 15).trans h.ctx))) (rsp ▸ live.clsR) (rsp ▸ live.clsW) live.zero
      (rsp ▸ live.pair) (rsp ▸ live.pairR) (rsp ▸ site.align) (rsp ▸ site.window.low)
      (rsp ▸ NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (localSpan 32 (by decide)) site.ctx) (fun r hr => region r hr 32 (by decide))
      (fun f hf => rsp ▸ NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (localSpan 32 (by decide)) (site.statics f hf))
      stack live.saved (rsp.trans (sp.trans h.sp)) p0.ret (kctl.trans (ctlU.trans ctrl))
    obtain ⟨out,run,ret,stores,index,flag,inv,hm,head,vac,allocs,_,pages,_⟩ := tail.run
    obtain ⟨after,caller',upper',held',change,choice,frame⟩ := parent_nested_publish_at_depth p0 mem child.caller upper held h.older fresh empty
      (rsp.trans (sp.trans h.sp)) member ix choices stride bit free vacant issued pos cnt fits out stores index inv hm head vac allocs
    exact ⟨out,_,run.mono (by decide),⟨ret,(congrArg (Value.get 1) flag).trans child.df,after,caller',upper',held',
      fun i hi => (change.rings i hi).trans (smaller i hi),change.vacancies.trans vacancies,child.init,
      .nest (usage:=useAt m sc) h.pages bound nested child.path pages,.inr choice⟩,frame⟩

theorem parent_child_result {c home d H I P sc n depth start m w u o} (p0 : ParentInput c home d H sc n depth)
    (h : ParentIssued c home d H I sc n depth start m) (nested : 16*unitsAt m sc+16≤2048)
    (b : ParentBranch m sc start w) (regs : RecursiveCallRegs w u)
    (entry : ParentChildEntry c home d H I sc depth start w u m)
    (child : ParentOutput c home ⟨u,nestedCallMem w m⟩ I (parentClass (unitsAt m sc)) (16*unitsAt m sc+12) (depth+1) o P) :
    ∃ out J, ExecWithin image 550 (AllocSlot.blk 102 Fn.alloc_slot.b102 o.values o.store []) out ∧
      ParentOutput c home d H sc n depth out J := by
  obtain ⟨out,J,run,result,_⟩ := parent_child_result_at_depth p0 h nested b regs entry child
  exact ⟨out,J,run,result⟩

end ProvableZdr.Mallocng.Malloc.Public
