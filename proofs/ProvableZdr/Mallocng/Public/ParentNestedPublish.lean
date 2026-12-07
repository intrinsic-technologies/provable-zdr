import ProvableZdr.Mallocng.Public.ParentEdits

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs Call word Range NumDisjoint KeptBytes)
open AllocSlot hiding blk

theorem parent_nested_publish_at_depth {c home H m P p sc n depth d v addr i count}
    (input : ParentInput c home d H sc n depth) (mem : MemoryState c m P) (caller : SlotCaller c m P home)
    (upper : ParentStackWords c depth d.mem m) (held : ParentHeld H P d.mem m)
    (older : ∀ a, H.Issued a → a∉H.metaAddrs++H.freeAddrs → a≠addr)
    (unused : addr∉P.metaAddrs++P.freeAddrs) (empty : P.rings sc=[])
    (top : word v 4=d.rsp-88) (member : p∈P.metas) (ix : i≤p.lastIdx)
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
    MemoryState c o.store J ∧ SlotCaller c o.store J home ∧ ParentStackWords c depth d.mem o.store ∧
      ParentHeld H J d.mem o.store ∧ ParentChange P J sc addr ∧ ChosenSlot J sc n o.values ∧
      (HeapFrameW c.H (ownWrites c 720) c.call.mem m P → HeapFrameW c.H (ownWrites c 720) c.call.mem o.store J) := by
  intro s m1 g J t o eq zero inv hm head vac allocs
  have hp := input.publicPre
  have geom := (parentSlot_geometry mem.inv.1 member ix choices nominal avail freed).1
  have cls := (input.classOf.fits input.small).1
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
  have change : ParentChange P J sc addr := by
    let base := P.addSlot (s.asGroup addr)
    have fresh : g.addr∉base.metaAddrs := fun mem => unused (List.mem_append_left _ mem)
    have old : base.rings g.sc=[] := cc ▸ empty
    have high : 1<g.sc := by rcases input.choices with e|e|e <;> omega
    have ch := ParentChange.publish fresh old high
    exact ⟨fun a hi hu ne => ch.old a hi hu ne,fun j hj => ch.rings j (cc ▸ hj),ch.vacancies⟩
  have cap : entryOffset depth+88≤stackScratch := by have := input.levels;unfold entryOffset stackScratch;omega
  have top' : word v 4=c.call.rsp-BitVec.ofNat 64 (entryOffset depth+88) := by
    rw [top,input.sp,BitVec.sub_sub,BitVec.ofNat_add];rfl
  have interior {w} (site : SlotInterior p i w) : ScratchDepth.SlotStore c P (entryOffset depth) w ∧ ParentEdit c P depth addr w := by
    obtain ⟨owner,_,provenance,region,sub⟩ := mem.inv.1.groupRoot p member
    exact ⟨.inr (.inr (interior_write mem.inv.1 member ix vacant site)),.ring (.group region rfl (interiorWithinRoot ix site sub))⟩
  have fits : entryOffset depth+96+amDepth ≤ 720 := ScratchDepth.malloc_meta_scratch_le input.levels
  have sites : ∀ w ∈ ([(word v 4+16,4)] ++ [(s.ptr-3,1),(s.ptr-2,2)]) ++ nestedWrites s g,
      ScratchDepth.SlotStore c P (entryOffset depth) w ∧ ParentEdit c P depth addr w := by
    intro w hw
    rcases List.mem_append.mp hw with pre|pub
    · rcases List.mem_append.mp pre with spill|hdr
      · obtain rfl := List.mem_singleton.mp spill
        have below : ScratchDepth.SlotStackStore c (entryOffset depth) (word v 4+16,4) :=
          ⟨entryOffset depth+72,by omega,by dsimp only;omega,by dsimp only;rw [top',BitVec.ofNat_add,BitVec.ofNat_add];bv_omega⟩
        exact ⟨.inl below,.stack below.wide⟩
      · exact interior (parent_header_sites mem.inv.1 member geom hdr)
    · rcases nestedWrites_sites mem.inv member geom issued back hp.code (cc ▸ cls) pub with inside|ms|gs|ctx
      · exact interior inside
      · exact ⟨.inr (.inr (issued_write mem.inv.1 issued ms)),.current ms⟩
      · exact ⟨.inr (.inr (area w gs)),.ring (.group reg rfl (gs.trans part))⟩
      · exact ⟨.inr (.inl ctx),.ring (.ctx ctx)⟩
  obtain ⟨frame,caller',up,held'⟩ := parent_finish_state hp input.positive (by omega) mem caller upper held older issued (eq ▸ k)
    (fun w hw => ⟨(sites w hw).1.wide,(sites w hw).2⟩) change inv rfl allocs rfl

  have bits := new_group_taken_bits (sc:=sc) (pages:=0) addr s.ptr (memLoad (nestedMark m1 addr s.ptr s.hdr) (s.ptr+8) 8) last (Nat.le_refl _)
  refine ⟨frame,caller',up,held',change,⟨t,0,hm,head,cc,zero,Nat.zero_le _,bits.1,bits.2,
    fun u hu e => (vac u hu e.symm).symm,layout_of_bounds (inv.1.classBounds t hm (cc ▸ cls)) (cc ▸ input.classOf) input.small,
    stride ▸ (input.classOf.fits input.small).2⟩,?_⟩
  intro prior
  exact ScratchDepth.slot_stores_frame hp mem caller prior (eq ▸ k) (fun w hw => (sites w hw).1) rfl

theorem parent_nested_publish {c home H m P p sc n depth d v addr i count}
    (input : ParentInput c home d H sc n depth) (mem : MemoryState c m P) (caller : SlotCaller c m P home)
    (upper : ParentStackWords c depth d.mem m) (held : ParentHeld H P d.mem m)
    (older : ∀ a, H.Issued a → a∉H.metaAddrs++H.freeAddrs → a≠addr)
    (unused : addr∉P.metaAddrs++P.freeAddrs) (empty : P.rings sc=[])
    (top : word v 4=d.rsp-88) (member : p∈P.metas) (ix : i≤p.lastIdx)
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
    MemoryState c o.store J ∧ SlotCaller c o.store J home ∧ ParentStackWords c depth d.mem o.store ∧
      ParentHeld H J d.mem o.store ∧ ParentChange P J sc addr ∧ ChosenSlot J sc n o.values := by
  intro s m1 g J t o eq zero inv hm head vac allocs
  obtain ⟨mem',caller',up,held',change,choice,_⟩ := parent_nested_publish_at_depth input mem caller upper held older
    unused empty top member ix choices nominal avail freed vacant issued pos cnt fits o eq zero inv hm head vac allocs
  exact ⟨mem',caller',up,held',change,choice⟩

end ProvableZdr.Mallocng.Malloc.Public
