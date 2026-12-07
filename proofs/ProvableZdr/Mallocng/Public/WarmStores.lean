import ProvableZdr.Mallocng.ScratchDepth.SlotStores
import ProvableZdr.Mallocng.Public.MetaReturn

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs Call word Range NumDisjoint KeptBytes)
open AllocSlot hiding blk

theorem issued_write {E H a w} (wf : HeapWF E H) (issued : H.Issued a) (sub : Within w (a,40)) : Free.MetaWrite H w := by
  obtain ⟨A,hA,j,hj,e,_⟩ := issued
  obtain ⟨r,hr,kind,win,_⟩ := wf.layout.slot_region (show AreaSlot H a from ⟨A,hA,j,hj,e⟩)
  refine ⟨⟨r,hr,by rw [kind];rfl,sub.trans win⟩,?_⟩
  intro x hx
  obtain ⟨t,ht,⟨b,grp⟩,lo,hi⟩ := wf.allocsGroup x hx
  have ne : t≠r := by intro eq; rw [eq,kind] at grp; cases grp
  exact NumDisjoint.within (show Within x t.range from ⟨lo,hi⟩) (sub.trans win) (wf.layout.regions_disjoint ht hr ne)

theorem interior_write {E H p i w} (wf : HeapWF E H) (member : p∈H.metas) (ix : i≤p.lastIdx)
    (vacant : ∀ t∈H.slots, p.addr=t.owner → i≠t.idx) (site : SlotInterior p i w) : Free.MetaWrite H w := by
  obtain ⟨root,_,prov,hr,part⟩ := wf.groupRoot p member
  exact ⟨⟨_,hr,rfl,interiorWithinRoot ix site part⟩,wf.vacantRangeAllocs member ix site vacant⟩

theorem new_group_taken_bits (addr base : BitVec 64) {sc last active pages : Nat} (b : BitVec 8)
    (hl : last<32) (ha : active≤last) :
    let g := newGroup addr base sc last active pages b
    (g.avail-1).getLsbD 0=false ∧ g.freed.getLsbD 0=false := by
  exact (by decide : ∀ l,l<32 → ∀ a,a≤l →
    (((2:BitVec 32) <<< a - 1)-1).getLsbD 0=false ∧
    ((((2:BitVec 32) <<< l - 1 : BitVec 32)-((2:BitVec 32) <<< a - 1 : BitVec 32)):BitVec 32).getLsbD 0=false) last hl active ha

/-- Stores including the recursive call's arguments, return tag, and six saves. -/
theorem warm_call_stores_at_depth {c H m w u p} (wf : HeapWF c.E H) (hp : p∈H.metas)
    (sp : word w 4=c.call.rsp-168) (regs : RecursiveCallRegs w u) :
    let z := availOutput ⟨u,nestedCallMem w m⟩ p
    ∃ W, KeptBytes m z W ∧ ∀ x∈W, ScratchDepth.SlotStore c H 128 x := by
  intro z
  let d : Call := ⟨u,nestedCallMem w m⟩
  have stack : d.rsp=c.call.rsp-176 := by rw [show d.rsp=word w 4-8 from regs.rsp,sp,BitVec.sub_sub];rfl
  refine ⟨_,(recursiveCall_kept w m).trans (availOutput_kept d p),?_⟩
  intro x hx
  rcases List.mem_append.mp hx with first|last
  · simp only [recursiveWrites,List.mem_cons,List.not_mem_nil,or_false] at first
    rcases first with rfl|rfl|rfl
    · exact .inl ⟨144,by decide,by change 128+8≤144;decide,by dsimp only;rw [sp];bv_omega⟩
    · exact .inl ⟨152,by decide,by change 128+4≤152;decide,by dsimp only;rw [sp];bv_omega⟩
    · exact .inl ⟨176,by decide,by change 128+8≤176;decide,by dsimp only;rw [sp];bv_omega⟩
  · rcases List.mem_append.mp last with saves|mask
    · obtain ⟨⟨j,val⟩,hj,rfl⟩ := List.mem_map.mp saves
      have bound := j.isLt
      refine .inl ⟨176+8*j.val,by omega,by dsimp;omega,?_⟩
      change ProvableZdr.Llama2c.StackWords.slot d j=_
      rw [ProvableZdr.Llama2c.StackWords.slot,stack,BitVec.sub_sub,BitVec.ofNat_add];rfl
    · obtain rfl := List.mem_singleton.mp mask; exact .inr (.inr (availableWrite wf hp))

theorem warm_call_stores {c H m w u p} (wf : HeapWF c.E H) (hp : p∈H.metas)
    (sp : word w 4=c.call.rsp-168) (regs : RecursiveCallRegs w u) :
    let z := availOutput ⟨u,nestedCallMem w m⟩ p
    ∃ W, KeptBytes m z W ∧ ∀ x∈W, InnerWrite c H x := by
  obtain ⟨W,stored,sites⟩ := warm_call_stores_at_depth wf hp sp regs
  exact ⟨W,stored,fun x hx => (sites x hx).wide⟩

/-- The capacity spill, parent headers and nested group construction fit the
public scratch, malloc context, and the unused parts of allocator regions. -/
theorem warm_publish_frame_at_depth {c m P p sc d v addr i count} (hp : HeapPre c c.call.args c.call.mem)
    (input : SlotInput c sc d) (mem : MemoryState c m P) (caller : SlotCaller c m P sc)
    (top : word v 4=c.call.rsp-168) (member : p∈P.metas) (ix : i≤p.lastIdx)
    (choices : p.sc=15 ∨ p.sc=19 ∨ p.sc=23) (nominal : p.stride=16*sizeClass p.sc)
    (avail : p.avail.getLsbD i=false) (freed : p.freed.getLsbD i=false)
    (vacant : ∀ t∈P.slots, p.addr=t.owner → i≠t.idx) (issued : P.Issued addr)
    (pos : 0<count) (cnt : count≤32) (fits : 16+16*sizeClass sc*count≤p.stride) :
    let s := parentSlot p i
    let m1 := parentHeader (capacityStore v m p.sc) p i
    let g := nestedGroup (nestedMark m1 addr s.ptr s.hdr) addr s.ptr sc count
    let J := publishedHeap (P.addSlot (s.asGroup addr)) g
    let t := selfLinked {g with avail:=g.avail-1}
    ∀ o : Output, o.store=nestedOutput m1 s g → word o.values 0=0 → HeapInv c.E o.store J → t∈J.metas →
    J.active sc=addr → (∀ u∈J.slots,u.owner=addr → u.idx≠0) → J.allocs=P.allocs →
    MemoryState c o.store J ∧ SlotCaller c o.store J sc ∧ ChosenSlot J sc (request c) o.values ∧
      (HeapFrameW c.H (ownWrites c 720) c.call.mem m P → HeapFrameW c.H (ownWrites c 720) c.call.mem o.store J) := by
  intro s m1 g J t o eq zero inv hm head vac allocs
  have geom := (parentSlot_geometry mem.inv.1 member ix choices nominal avail freed).1
  have cls := (input.chosen.fits input.small).1
  have last : count-1<32 := by omega
  obtain ⟨cc,ll,_,_,pg⟩ := newGroup_fields (pages:=0) addr s.ptr (memLoad (nestedMark m1 addr s.ptr s.hdr) (s.ptr+8) 8)
    (by omega : sc<64) last (Nat.le_refl _) (by decide)
  change g.sc=sc at cc; change g.lastIdx=count-1 at ll; change g.maplen=0 at pg
  have stride : g.stride=16*sizeClass sc := by rw [Meta.stride,ite_eq_right (fun h => h.2 pg),cc]
  have countEq : g.lastIdx+1=count := by omega
  have fit : 16*s.offset+g.extent.2≤p.stride*(s.idx+1) := by
    change 16*(sizeClass p.sc*i)+(16+g.stride*(g.lastIdx+1))≤p.stride*(i+1)
    have mul : p.stride*i=16*(sizeClass p.sc*i) := by rw [nominal,Nat.mul_assoc]
    rw [stride,countEq,Nat.mul_succ,mul]; exact Nat.add_le_add_left fits _
  have apart := GroupApart.nestedSlot (s:=s.asGroup addr) mem.inv.1 member rfl (geom.asGroup addr) (g:=g) rfl rfl pg fit vacant
  obtain ⟨root,_,prov,reg,part⟩ := inv.1.groupRoot t hm
  have back : HasBacking P g := ⟨_,reg,⟨_,rfl⟩,part⟩
  have area (w : Range) (sub : Within w g.extent) : Free.MetaWrite P w :=
    ⟨⟨_,reg,rfl,sub.trans part⟩,fun a ha => NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ sub
      (apart.users a (HeapState.addSlot_noUser (s:=s.asGroup addr) (child:=addr) rfl ▸ ha))⟩
  have k := ((KeptBytes.store m (word v 4+16) (BitVec.ofNat 32 (parentCapacity p.sc))).trans
    (parentHeader_kept (capacityStore v m p.sc) p i)).trans (nestedOutput_kept m1 s g)
  have sites : ∀ w ∈ ([(word v 4+16,4)] ++ [(s.ptr-3,1),(s.ptr-2,2)]) ++ nestedWrites s g,
      ScratchDepth.SlotStore c P 128 w := by
    intro w hw
    rcases List.mem_append.mp hw with pre|pub
    · rcases List.mem_append.mp pre with spill|hdr
      · obtain rfl := List.mem_singleton.mp spill
        exact .inl ⟨152,by decide,by change 128+4≤152; decide,by dsimp only;rw [top];bv_omega⟩
      · exact .inr (.inr (interior_write mem.inv.1 member ix vacant (parent_header_sites mem.inv.1 member geom hdr)))
    · rcases nestedWrites_sites mem.inv member geom issued back hp.code (cc ▸ cls) pub with inside|ms|gs|ctx
      · exact .inr (.inr (interior_write mem.inv.1 member ix vacant inside))
      · exact .inr (.inr (issued_write mem.inv.1 issued ms))
      · exact .inr (.inr (area w gs))
      · exact .inr (.inl ctx)
  have framed := inner_store_frame hp mem caller (eq ▸ k) (fun w hw => (sites w hw).wide) inv rfl allocs rfl
  have bits := new_group_taken_bits (sc:=sc) (pages:=0) addr s.ptr (memLoad (nestedMark m1 addr s.ptr s.hdr) (s.ptr+8) 8) last (Nat.le_refl _)
  refine ⟨framed.1,framed.2,⟨t,0,hm,head,cc,zero,Nat.zero_le _,bits.1,bits.2,
    fun u hu e => (vac u hu e.symm).symm,layout_of_bounds (inv.1.classBounds t hm (cc ▸ cls)) (cc ▸ input.chosen) input.small,
    stride ▸ (input.chosen.fits input.small).2⟩,?_⟩
  intro prior
  exact ScratchDepth.slot_stores_frame hp mem caller prior (eq ▸ k) sites rfl

theorem warm_publish_frame {c m P p sc d v addr i count} (hp : HeapPre c c.call.args c.call.mem)
    (input : SlotInput c sc d) (mem : MemoryState c m P) (caller : SlotCaller c m P sc)
    (top : word v 4=c.call.rsp-168) (member : p∈P.metas) (ix : i≤p.lastIdx)
    (choices : p.sc=15 ∨ p.sc=19 ∨ p.sc=23) (nominal : p.stride=16*sizeClass p.sc)
    (avail : p.avail.getLsbD i=false) (freed : p.freed.getLsbD i=false)
    (vacant : ∀ t∈P.slots, p.addr=t.owner → i≠t.idx) (issued : P.Issued addr)
    (pos : 0<count) (cnt : count≤32) (fits : 16+16*sizeClass sc*count≤p.stride) :
    let s := parentSlot p i
    let m1 := parentHeader (capacityStore v m p.sc) p i
    let g := nestedGroup (nestedMark m1 addr s.ptr s.hdr) addr s.ptr sc count
    let J := publishedHeap (P.addSlot (s.asGroup addr)) g
    let t := selfLinked {g with avail:=g.avail-1}
    ∀ o : Output, o.store=nestedOutput m1 s g → word o.values 0=0 → HeapInv c.E o.store J → t∈J.metas →
    J.active sc=addr → (∀ u∈J.slots,u.owner=addr → u.idx≠0) → J.allocs=P.allocs →
    MemoryState c o.store J ∧ SlotCaller c o.store J sc ∧ ChosenSlot J sc (request c) o.values := by
  intro s m1 g J t o eq zero inv hm head vac allocs
  obtain ⟨mem',caller',choice,_⟩ := warm_publish_frame_at_depth hp input mem caller top member ix choices nominal
    avail freed vacant issued pos cnt fits o eq zero inv hm head vac allocs
  exact ⟨mem',caller',choice⟩

end ProvableZdr.Mallocng.Malloc.Public
