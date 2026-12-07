import ProvableZdr.Mallocng.AllocSlot.NestedFrame

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (KeptBytes NumDisjoint Range AllInjective)

theorem nestedWrites_sites {E H m p s g} (inv : HeapInv E m H) (hp : p∈H.metas) (geom : SlotGeom p s)
    (issued : H.Issued g.addr) (back : HasBacking H g) (code : E.code=image.code) (cls : g.sc<48)
    {w : Range} (hw : w∈nestedWrites s g) :
    SlotInterior p s.idx w ∨ Within w (g.addr,40) ∨ Within w g.extent ∨ Within w (ctxAddr,ctxSize) := by
  have ⟨a,ha,k,hk,eq,_⟩ := issued
  have area := back.initArea inv.1.layout inv.2.1 (show AreaSlot H g.addr from ⟨a,ha,k,hk,eq⟩) code
  rcases List.mem_append.mp hw with prep|pub
  · rcases List.mem_append.mp prep with mark|loop
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at mark
      rcases mark with rfl|rfl|rfl
      · exact .inl (nestedTag_interior inv.1 hp geom)
      · exact .inr (.inl (struct_sub area.metaR.1 (o:=32) (n:=8) (by decide)))
      · exact .inl (nestedTag_interior inv.1 hp geom)
    · exact .inr (.inr (.inl (boundaryWritesWithin (back.low inv.1.layout) _ _ (by omega) loop).1))
  · rcases List.mem_append.mp pub with init|tail
    · rcases initWrites_sites area init with rfl|metaSite|groupSite
      · exact .inr (.inr (.inr (initContext_apart inv.1.layout _ cls (Or.inl rfl)).1))
      · exact .inr (.inl metaSite)
      · exact .inr (.inr (.inl (groupSite.trans ⟨Nat.le_refl _,by dsimp [Meta.extent];omega⟩)))
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at tail
      rcases tail with rfl|rfl
      · exact .inr (.inl ⟨Nat.le_refl _,by dsimp;omega⟩)
      · exact .inr (.inr (.inr (activeAddr_within cls)))

/-- From retagging the parent through queuing the child, every byte of
every old public allocation survives all stores. -/
theorem nestedOutput_users {E H m p s g} (inv : HeapInv E m H) (inj : AllInjective m) (hp : p∈H.metas)
    (geom : SlotGeom p s) (vacant : ∀ t∈H.slots,p.addr=t.owner → s.idx≠t.idx) (issued : H.Issued g.addr)
    (back : HasBacking H g) (code : E.code=image.code) (cls : g.sc<48)
    (users : ∀ a∈H.allocs, NumDisjoint a g.extent) : BytesKept m (nestedOutput m s g) H.allocs := by
  have ⟨a,ha,k,hk,eq,_⟩ := issued
  obtain ⟨r,hr,area,part,_⟩ := inv.1.layout.slot_region (show AreaSlot H g.addr from ⟨a,ha,k,hk,eq⟩)
  intro buf hb i hi
  obtain ⟨t,ht,⟨o,kind⟩,l,h⟩ := inv.1.allocsGroup buf hb
  have win : Within buf t.range := ⟨l,h⟩
  have low := Nat.le_trans win.2 (inv.1.regionsLow t ht)
  have pos : (buf.1+BitVec.ofNat 64 i).toNat=buf.1.toNat+i :=
    toNat_add_ofNat low hi
  have bw : Within (buf.1+BitVec.ofNat 64 i,1) buf := ⟨by dsimp only;omega,by dsimp only;omega⟩
  have diff : t≠r := by intro same; rw [same,area] at kind; contradiction
  apply (nestedOutput_kept m s g).bytes _ (by omega)
  intro w hw
  have wl : w.1.toNat+w.2≤Memory.userLimit := by
    rcases nestedWrites_scope inv hp geom issued back code cls hw with ⟨sub,_⟩|⟨r,hr,sub⟩
    · exact Nat.le_trans sub.2 inv.2.1.ctxRW.1.1
    · exact Nat.le_trans sub.2 (inv.1.regionsLow r hr)
  apply inj.apart (by omega) wl
  rcases nestedWrites_sites inv hp geom issued back code cls hw with site|metaSite|groupSite|ctx
  · exact NumDisjoint.within bw ⟨Nat.le_refl _,Nat.le_refl _⟩ (inv.1.vacantRangeAllocs hp geom.idxLe site vacant buf hb)
  · exact NumDisjoint.within (bw.trans win) (metaSite.trans part) (inv.1.layout.regions_disjoint ht hr diff)
  · exact NumDisjoint.within bw groupSite (users buf hb)
  · exact NumDisjoint.within (bw.trans win) ctx (inv.1.regionsCtx t ht)

end ProvableZdr.Mallocng.AllocSlot
