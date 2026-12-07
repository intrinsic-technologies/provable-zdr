import ProvableZdr.Mallocng.ScratchDepth.RecycleFrame
import ProvableZdr.Mallocng.Public.ParentEdits
import ProvableZdr.Mallocng.Public.GroupPublish

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word Range NumDisjoint savedControls ExecWithin)
open ProvableZdr.Llama2c.Musl.Mman
open AllocSlot hiding blk

/-- The mmap response takes either the bounded recycle return or the concrete group publication.
The measured instruction bound and the recursive caller's observations cover both outcomes. -/
theorem parent_map_result_at_depth {c home d H I sc n depth v m w z u o zs planned}
    (p : ParentInput c home d H sc n depth) (h : ParentIssued c home d H I sc n depth v m)
    (large : 2048<16*unitsAt m sc+16) (regs : mapCalleeRegs w=mapCalleeRegs v)
    (counts : planned=groupCount sc (useAt m sc) ∨ planned=2 ∨ planned=3 ∨ planned=5)
    (plan : ChosenMapPages sc planned n w) (enter : MmapCallRegs w u)
    (entry : ParentMapEntry c home d H I depth (word v 5) (word w 10) ⟨u,mmapCallMem w z⟩)
    (post : mmapSpec.post ⟨u,mmapCallMem w z⟩ o zs) (df : o.values[22]=w[22]) :
    ∃ out J, ExecWithin image 132 (AllocSlot.blk 66 Fn.alloc_slot.b66 o.values o.store []) out ∧
      ParentOutput c home d H sc n depth out J ∧ HeapFrameW c.H (ownWrites c 720) c.call.mem out.store J := by
  have hp := p.publicPre
  have cls := (p.classOf.fits p.small).1
  have ret : (⟨u,mmapCallMem w z⟩ : Call).Returns o := by
    rcases post with ⟨_,_,_,_,_,_,_,_,_,_,ret,_⟩|⟨_,_,ret,_⟩ <;> exact ret
  obtain ⟨extra,layout,zeros,view⟩ := parent_map_reply p entry h.issued enter.args post
  have measured := Budget.registerMapSize cls p.small counts plan
  obtain ⟨count,pages,sizeWord,countWord,pmin,pmax,cmin,cmax,policy⟩ := plan
  have pgCount : LinuxUser.Syscalls.Memory.Range.pageCount (word w 10)=pages := by
    rw [sizeWord];unfold LinuxUser.Syscalls.Memory.Range.pageCount BackingStore.pageCount BackingStore.pageSize
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  rw [pgCount] at layout measured
  simp only [mapCalleeRegs,List.cons.injEq,and_true] at regs
  have wSp : word w 4=d.rsp-88 := (congrArg (Value.get 64) regs.1).trans h.sp
  have stackSp : word o.values 4=word w 4 := by
    have sp := ret.2.1
    change word o.values 4=word u 4+8 at sp
    rw [sp,enter.rsp];bv_omega
  have len : word w 4+16=d.rsp-72 := by rw [wSp];bv_omega
  have ctl : savedControls w=savedControls v := by
    unfold savedControls;rw [regs.2.2.2.2.2.2.2.2,regs.2.2.2.2.2.2.2.1]
  have wDf : w[22].get 1=0 := (congrArg (Value.get 1) regs.2.2.2.2.2.2.1).trans h.df
  have addrEq : word w 5=word v 5 := congrArg (Value.get 64) regs.2.1
  have span {J} (site : RecursiveSite J o.store (word w 4)) : Within (word w 4,16) (recursiveWindow (word w 4)) := by
    apply Within.trans _ site.inside
    have off := site.window.words.1
    constructor <;> dsimp only <;> omega
  rcases layout with ⟨fail,rfl⟩|⟨place,rfl⟩
  · have orig : mapHeap I []=I := by simp [mapHeap]
    rw [orig] at view
    obtain ⟨stack,site⟩ := parent_stack_at p view.caller wSp
    have field := span site
    have lenSub : Within (word w 4+16,8) (recursiveWindow (word w 4)) := by
      apply Within.trans _ site.inside
      have a := site.window.words;constructor <;> dsimp only <;> omega
    have ptr := ret.2.2.2.1.trans ((congrArg (Value.get 64) (enter.kept 5 (by decide) (by decide))).trans addrEq)
    have control : savedControls u=savedControls w := by
      unfold savedControls;rw [enter.kept 53 (by decide) (by decide),enter.kept 39 (by decide) (by decide)]
    have tail := Tail.mapFailed (c:=d) o.values view.mem.inv view.mem.inj hp.code h.issued h.unlisted fail ptr
      (stackSp ▸ site.rd.sub lenSub.1 lenSub.2) (stackSp ▸ site.rd.sub field.1 field.2) (stackSp ▸ site.align)
      (stackSp ▸ wSp ▸ view.pair) (fun r hr => stackSp ▸ NumDisjoint.within field ⟨Nat.le_refl _,Nat.le_refl _⟩ (site.regions r hr).symm)
      stack view.saves (stackSp.trans wSp) p.ret (ret.2.2.2.2.2.2.2.2.trans (control.trans (ctl.trans h.control)))
    obtain ⟨out,run,returns,ax,flag,stores,inv,_,pg,_⟩ := tail.run
    exact ⟨out,_,run.mono (by decide),parent_recycle_output p view.mem view.caller view.upper view.held h.older h.issued
      h.smaller h.vacancies h.init (.refused h.pages pg) returns ((congrArg (Value.get 1) (flag.trans df)).trans wDf) ax stores inv, ScratchDepth.recycle_frame hp view.mem view.caller view.frame h.issued stores⟩
  · have ok : word o.values 0≠BitVec.allOnes 64 := by
      intro e;have bound := place.ceiling;rw [e] at bound
      exact (by decide : ¬(BitVec.allOnes 64).toNat≤AddressSpace.userAddressLimit) (Nat.le_trans (Nat.le_add_right _ _) bound)
    let addr := word v 5
    let base := word o.values 0
    let r := groupRegion base addr pages
    let J := mapHeap I [r]
    let g := mappedGroup o.store addr base sc count (16*sizeClass sc) pages
    have last : count-1<32 := by omega
    have active := Nat.min_le_left (count-1) (4080/(16*sizeClass sc)-1)
    obtain ⟨cc,ll,_,_,pg⟩ := newGroup_fields (pages:=pages) addr base
      (memLoad (mappedSetup o.store addr pages) (base+8) 8) (by omega : sc<64) last active (by omega)
    change g.sc=sc at cc;change g.lastIdx=count-1 at ll;change g.maplen=pages at pg
    have nEq : g.lastIdx+1=count := by omega
    have size := policy g nEq pg
    have sizing : count=1 ∨ 16+16*sizeClass sc*count≤pages*4096 := by
      rcases size with ⟨nc,np⟩|⟨one,_⟩
      · right;rw [←nEq,nc,Nat.mul_assoc,←pg,np];omega
      · left;omega
    have fits := mappedGroup_fits cc nEq pg pmin sizing
    have inside : Within g.extent r.range := ⟨Nat.le_refl _,Nat.add_le_add_left fits base.toNat⟩
    have hr : r∈J.regions := List.mem_append_right _ List.mem_cons_self
    have back : HasBacking J g := ⟨r,hr,⟨addr,rfl⟩,inside⟩
    have apart := GroupApart.newMapping h.mem.inv.1 view.mem.inv.1 inside
    obtain ⟨stack,site⟩ := parent_stack_at p view.caller wSp
    have field := span site
    have lenSub : Within (word w 4+16,8) (recursiveWindow (word w 4)) := by
      apply Within.trans _ site.inside
      have a := site.window.words;constructor <;> dsimp only <;> omega
    obtain ⟨w',go,ready,sp,flag,ctrl⟩ := mmap_success_resume [] sc count (16*sizeClass sc) pages enter ret
      ((congrArg (Value.get 64) regs.2.2.2.2.2.1).trans h.ctx)
      ((congrArg (Value.get 64) regs.2.2.1).trans h.class12)
      ((congrArg (Value.get 64) regs.2.2.2.2.1).trans h.class14)
      ((congrArg (Value.get 64) regs.2.2.2.1).trans h.stride) countWord (len ▸ view.length.trans sizeWord)
      (site.rd.sub lenSub.1 lenSub.2) ok
    have tail := Tail.mapped (c:=d) w' addr base sc count pages (useAt m sc) h.mem.inv.1 view.mem.inj hp.code
      cls cmin cmax pmin (by omega) place.aligned large sizing h.issued h.unlisted h.empty (by simpa only [addr,base,addrEq] using ready) view.links
      (sp ▸ wSp ▸ view.pair) (sp ▸ site.rd.sub field.1 field.2) (sp ▸ site.align)
      (sp ▸ NumDisjoint.within field ⟨Nat.le_refl _,Nat.le_refl _⟩ site.ctx.symm) view.saves
      (sp.trans wSp) p.ret (ctrl.trans (ctl.trans h.control)) ⟨_,_,p.classOf,p.small,counts,size⟩
      view.mem.inv stack (fun r hr => sp ▸ NumDisjoint.within field ⟨Nat.le_refl _,Nat.le_refl _⟩ (site.regions r hr).symm)
      (zeros r List.mem_cons_self g rfl fits)
    obtain ⟨out,run,returns,stores,ax,dir,inv,member,head,vacant⟩ := tail.run
    let taken := selfLinked {g with avail:=g.avail-1}
    have bits := new_group_taken_bits (sc:=sc) (pages:=pages) addr base
      (memLoad (mappedSetup o.store addr pages) (base+8) 8) last active
    obtain ⟨shape,fit⟩ := freshMapped_layout (g:=taken) p.classOf p.small cc counts (policy taken nEq pg)
    have change : ParentChange J (publishedHeap J g) g.sc addr :=
      ParentChange.publish (fun listed => h.unlisted (List.mem_append_left _ listed))
        (cc ▸ h.empty) (by rcases p.choices with e|e|e <;> omega)
    have cap : entryOffset depth≤stackScratch := by have := p.levels;unfold entryOffset stackScratch;omega
    obtain ⟨fr,caller,upper,held⟩ := parent_finish_state p.publicPre p.positive cap view.mem view.caller view.upper view.held
      h.older h.issued (stores ▸ mappedPublish_kept o.store g pages)
      (fun _ hw => parent_publish_writes (g:=g) view.mem.inv h.issued back apart hp.code (cc ▸ cls) hw) change inv rfl rfl rfl
    have pageStep : J.dataPages≤I.dataPages+pages := Nat.le_of_eq (Budget.mapped I base addr pages)
    have tight := ScratchDepth.slot_stores_frame (J:=publishedHeap J g) (offset:=0) hp view.mem view.caller view.frame
      (stores ▸ mappedPublish_kept o.store g pages)
      (fun _ hw => .inr (group_publish_heap_writes (c:=c) (g:=g) view.mem.inv h.issued back apart hp.code (cc ▸ cls) hw)) rfl
    exact ⟨out,_,go.exec run,⟨returns,(congrArg (Value.get 1) (dir.trans (flag.trans df))).trans wDf,fr,caller,upper,held,
      fun i hi => (change.rings i (cc ▸ hi)).trans (h.smaller i hi),change.vacancies.trans h.vacancies,h.init,
      .map h.pages measured pageStep rfl,
      .inr ⟨taken,0,member,head,cc,ax,Nat.zero_le _,bits.1,bits.2,fun t ht e => (vacant t ht e.symm).symm,shape,fit⟩⟩,tight⟩

theorem parent_map_result {c home d H I sc n depth v m w z u o zs planned}
    (p : ParentInput c home d H sc n depth) (h : ParentIssued c home d H I sc n depth v m)
    (large : 2048<16*unitsAt m sc+16) (regs : mapCalleeRegs w=mapCalleeRegs v)
    (counts : planned=groupCount sc (useAt m sc) ∨ planned=2 ∨ planned=3 ∨ planned=5)
    (plan : ChosenMapPages sc planned n w) (enter : MmapCallRegs w u)
    (entry : ParentMapEntry c home d H I depth (word v 5) (word w 10) ⟨u,mmapCallMem w z⟩)
    (post : mmapSpec.post ⟨u,mmapCallMem w z⟩ o zs) (df : o.values[22]=w[22]) :
    ∃ out J, ExecWithin image 132 (AllocSlot.blk 66 Fn.alloc_slot.b66 o.values o.store []) out ∧
      ParentOutput c home d H sc n depth out J := by
  obtain ⟨out,J,run,result,_⟩ := parent_map_result_at_depth p h large regs counts plan enter entry post df
  exact ⟨out,J,run,result⟩

end ProvableZdr.Mallocng.Malloc.Public
