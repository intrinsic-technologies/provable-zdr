import ProvableZdr.Mallocng.Public.GroupResult

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word savedControls NumDisjoint)
open ProvableZdr.Llama2c.Musl.Mman
open AllocSlot hiding blk

/-- Issued metadata, the new group header, and the context are the only
destinations of the construction and publication stores. -/
theorem group_publish_heap_writes {c : HeapCall} {H m g} (inv : HeapInv c.E m H) (issued : H.Issued g.addr)
    (back : HasBacking H g) (apart : GroupApart H g) (code : c.E.code=image.code)
    (cls : g.sc<48) {w} (hw : w∈mappedWrites g) : Within w (ctxAddr,ctxSize) ∨ Free.MetaWrite H w := by
  have sl : AreaSlot H g.addr := by obtain ⟨a,ha,k,hk,e,_⟩ := issued; exact ⟨a,ha,k,hk,e⟩
  have area := back.initArea inv.1.layout inv.2.1 sl code
  have ms {x} (sub : Within x (g.addr,40)) : Within x (ctxAddr,ctxSize) ∨ Free.MetaWrite H x := .inr (issued_write inv.1 issued sub)
  rcases List.mem_append.mp hw with setup|rest
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at setup
    rcases setup with rfl|rfl
    · exact ms (struct_sub area.metaR.1 (o:=32) (n:=8) (by decide))
    · exact .inl (by unfold Within;decide)
  · rcases List.mem_append.mp rest with init|queue
    · rcases initWrites_sites area init with rfl|mw|group
      · exact .inl (initContext_apart inv.1.layout g.sc cls (Or.inl rfl)).1
      · exact ms mw
      · obtain ⟨r,hr,⟨a,kind⟩,part⟩ := back
        have header : Within (g.group,9) g.extent := ⟨Nat.le_refl _,by dsimp [Meta.extent];omega⟩
        have sub := group.trans header
        exact .inr ⟨⟨r,hr,by rw [kind];rfl,sub.trans part⟩,
          fun x hx => NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ sub (apart.users x hx)⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at queue
      rcases queue with rfl|rfl
      · exact ms ⟨Nat.le_refl _,by dsimp;omega⟩
      · exact .inl (activeAddr_within cls)

theorem group_publish_writes {c H m g} (inv : HeapInv c.E m H) (issued : H.Issued g.addr)
    (back : HasBacking H g) (apart : GroupApart H g) (code : c.E.code=image.code)
    (cls : g.sc<48) {w} (hw : w∈mappedWrites g) : InnerWrite c H w :=
  .inr (group_publish_heap_writes (c:=c) inv issued back apart code cls hw)

private theorem small_word_inj {x y : Nat} (hx : x<2^64) (hy : y<2^64)
    (e : BitVec.ofNat 64 x=BitVec.ofNat 64 y) : x=y := by
  have h := congrArg BitVec.toNat e
  simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using h

/-- Assemble the failure recycle or the successful publication directly from
the wrapper's actual return value and the count and page choices at block 65. -/
theorem group_frame_mapped : GroupFrameFor ScratchDepth.MappedTail := by
  refine ⟨group_failed_at_depth_owner,?_⟩
  intro c s rs zs v m u o w sc count pages hp before enter post _ df reps ok clsWord cls countWord cmax sizeWord pmax ready sp flag ctrl
  cases before with
  | @mk sc' d start init H v m planned source h large path regs req state counts plan =>
    have here := Group65.mk source h large path regs req state counts plan
    obtain ⟨extra,layout,zeros,mem⟩ := group_output hp here h state regs enter post
    have measured := Budget.registerMapSize (h.input.chosen.fits h.input.small).1 h.input.small counts plan
    obtain ⟨count',pages',size',countWord',pmin,pmax',cmin,cmax',policy⟩ := plan
    have scSmall := (h.input.chosen.fits h.input.small).1
    simp only [mapCalleeRegs,List.cons.injEq,and_true] at regs
    have scEq := small_word_inj (by omega : sc<2^64) (by omega : sc'<2^64)
      (clsWord.symm.trans ((congrArg (Value.get 64) regs.2.2.1).trans h.class12))
    subst sc'
    have countEq := small_word_inj (by omega : count<2^64) (by omega : count'<2^64) (countWord.symm.trans countWord')
    subst count'
    have sizeEq := small_word_inj (by omega : 4096*pages<2^64) (by omega : 4096*pages'<2^64) (sizeWord.symm.trans size')
    have pagesEq : pages=pages' := by omega
    subst pages'
    have pgCount : LinuxUser.Syscalls.Memory.Range.pageCount (word v 10)=pages := by
      rw [sizeWord];unfold LinuxUser.Syscalls.Memory.Range.pageCount BackingStore.pageCount BackingStore.pageSize
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
    rw [pgCount] at layout
    rcases layout with ⟨fail,_⟩|⟨place,rfl⟩
    · exact False.elim (ok fail)
    let addr := word start 5
    let base := word o.values 0
    let r := groupRegion base addr pages
    let J := mapHeap H [r]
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
    have apart := GroupApart.newMapping h.memory.inv.1 mem.mem.inv.1 inside
    have stackSp : word w 4=word start 4 := sp.trans (congrArg (Value.get 64) regs.1)
    have top : word w 4=c.call.rsp-168 := by rw [stackSp,h.sp,h.input.rsp,BitVec.sub_sub];rfl
    have sub := stack_within (i:=168) (n:=16) hp (by decide) (by decide)
    have ext {x} (win : Within x (scratchBase c,stackScratch)) : Within x (scratchBase c,stackScratch+8) :=
      ⟨win.1,by have := win.2;dsimp only at *;omega⟩
    have same (x : ProvableZdr.Llama2c.Range) : Within x x := ⟨Nat.le_refl _,Nat.le_refl _⟩
    have regions (r) (hr : r∈J.regions) : NumDisjoint (word w 4,16) r.range := top ▸
      NumDisjoint.within (ext sub) (same _) (mem.caller.stackRegions r hr).symm
    have stack : SlotStack d J := by
      refine {h.stack with regions := ?_}
      intro r hr i;rw [inner_slot_addr h.input]
      exact NumDisjoint.within (same _) (ext (stack_within hp (by omega) (by have := i.isLt;unfold stackScratch;omega)))
        (mem.caller.stackRegions r hr)
    have ctl : savedControls v=savedControls start := by unfold savedControls;rw [regs.2.2.2.2.2.2.2.2,regs.2.2.2.2.2.2.2.1]
    have addrEq : word v 5=addr := congrArg (Value.get 64) regs.2.1
    have tail := Tail.mapped (c:=d) w addr base sc count pages (useAt init sc) h.memory.inv.1 mem.mem.inj hp.code
      cls cmin cmax pmin (by omega) place.aligned large sizing h.issued h.unused h.empty (addrEq ▸ ready) mem.links
      (top ▸ mem.pair) (top ▸ mem.caller.read.sub sub.1 sub.2) (stackSp ▸ h.site.align)
      (top ▸ NumDisjoint.within sub (same _) (hp.scratchApart _ (by simp [scratch])).1) mem.saves
      (stackSp.trans h.sp) h.input.ret (ctrl.trans (ctl.trans h.control)) ⟨_,_,h.input.chosen,h.input.small,counts,size⟩
      mem.mem.inv stack regions (zeros r List.mem_cons_self g rfl fits)
    refine .ready h.input tail reps ?_
    rintro out _ returns ⟨stores,ax,dir,inv,member,head,vacant⟩
    obtain ⟨fr,caller⟩ := inner_store_frame hp mem.mem mem.caller (stores ▸ mappedPublish_kept o.store g pages)
      (fun _ hw => group_publish_writes (g:=g) mem.mem.inv h.issued back apart hp.code (cc ▸ cls) hw) inv rfl rfl rfl
    have wide := ScratchDepth.same_stack_within hp.stack.1 (by decide : 720≤stackScratch) 0
    have tight := ScratchDepth.bounded_stores (J:=publishedHeap J g) mem.frame
      (stores ▸ mappedPublish_kept o.store g pages) mem.mem.inj mem.mem.sys mem.mem.inv
      (hp.code ▸ mem.caller.write.sub wide.1 wide.2) rfl
      (fun _ hw => .inr (group_publish_heap_writes (c:=c) (g:=g) mem.mem.inv h.issued back apart hp.code (cc ▸ cls) hw))
    have bits := new_group_taken_bits (sc:=sc) (pages:=pages) addr base (memLoad (mappedSetup o.store addr pages) (base+8) 8) last active
    let taken := selfLinked {g with avail:=g.avail-1}
    obtain ⟨shape,fit⟩ := freshMapped_layout (g:=taken) h.input.chosen h.input.small cc counts (policy taken nEq pg)
    have pageStep : J.dataPages ≤ H.dataPages + pages := Nat.le_of_eq (Budget.mapped H base addr pages)
    have route : Budget.SlotPath sc (request c) c.H (publishedHeap J g) :=
      .map h.pages (pgCount ▸ measured) pageStep rfl
    have other (small : request c ≤ 28) : Budget.SmallSuccess c.H (publishedHeap J g) := by
      have tooSmall := (pieceGroupCount sc (useAt init sc) (piece_class h.input.chosen small)).2
      unfold unitsAt at large
      omega
    have budget := SlotBudget.success (v:=out.values) h.input route other inv.1 member
    refine ⟨_,slot19_of_return hp h.input returns ((congrArg (Value.get 1) (dir.trans (flag.trans (df.trans regs.2.2.2.2.2.2.1)))).trans h.df)
      fr caller budget (.inr ⟨_,0,member,head,cc,ax,Nat.zero_le _,bits.1,bits.2,fun t ht e => (vacant t ht e.symm).symm,shape,fit⟩),tight,?_⟩
    intro _ x hx active
    have eq := inv.1.layout.meta_unique member hx (active.symm.trans head)
    subst x
    change g.maplen ≠ 0
    omega

theorem group_frame_at_depth : GroupFrameFor (ScratchDepth.SlotTailAt 720) := by
  refine ⟨group_failed_at_depth,?_⟩
  intro c s rs zs v m u o w sc count pages hp before enter post effect df reps ok cw cls nw cap sz max ready sp flag ctrl
  exact (group_frame_mapped.mapped hp before enter post effect df reps ok cw cls nw cap sz max ready sp flag ctrl).forget

theorem group_frame : GroupFrame := by
  refine ⟨group_failed,?_⟩
  intro c s rs zs v m u o w sc count pages hp before enter post effect df reps ok cw cls nw cap sz max ready sp flag ctrl
  exact (group_frame_at_depth.mapped hp before enter post effect df reps ok cw cls nw cap sz max ready sp flag ctrl).forget

end ProvableZdr.Mallocng.Malloc.Public
