import ProvableZdr.Mallocng.AllocSlot.MappedPrefix

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective NumDisjoint KeptBytes Range)

/-- Separation from the raw map-length store and the context suffices to
carry a read through both stores that precede the common initializer. -/
theorem mappedInput_apart {E H m addr} (inv : HeapInv E m H) (slot : AreaSlot H addr)
    {a : Range} (apartMeta : NumDisjoint a (addr+32,8)) (ctx : NumDisjoint a (ctxAddr,ctxSize))
    (w : Range) (hw : w∈[(addr+32,8),(ctxAddr+12,4)]) :
    w.1.toNat+w.2≤Memory.userLimit ∧ NumDisjoint a w := by
  obtain ⟨r,hr,_,part,_⟩ := inv.1.layout.slot_region slot
  have low := Nat.le_trans part.2 (inv.1.regionsLow r hr)
  have sub := struct_sub low (o:=32) (n:=8) (by decide)
  rcases List.mem_cons.mp hw with rfl|h
  · exact ⟨Nat.le_trans sub.2 low,apartMeta⟩
  · obtain rfl := List.mem_singleton.mp h
    have win := (initContext_apart inv.1.layout 0 (by decide) (Or.inr rfl)).1
    exact ⟨by decide,NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ win ctx⟩

/-- Preparing the mapped header preserves the null links returned by
alloc_meta, the stack's replicated meta pointer, and all boundary bytes. -/
theorem mappedSetup_inputs {E H m g} (inv : HeapInv E m H) (inj : AllInjective m) (slot : AreaSlot H g.addr)
    (back : HasBacking H g) (pages : Nat) (p : BitVec 64) (rd : Readable m p 16)
    (apartCtx : NumDisjoint (p,16) (ctxAddr,ctxSize))
    (apartRegions : ∀ r∈H.regions, NumDisjoint (p,16) r.range)
    (zero : memLoad m g.addr 128=0) (spill : memLoad m p 128=pairOf g.addr)
    (bounds : ∀ i,i≤g.lastIdx+1 → Field.Holds m ⟨g.slotStart i-4,1,0⟩) :
    let z := mappedSetup m g.addr pages
    memLoad z g.addr 128=0 ∧ memLoad z p 128=pairOf g.addr ∧
    ∀ i,i≤g.lastIdx+1 → Field.Holds z ⟨g.slotStart i-4,1,0⟩ := by
  let kept := mappedSetup_kept m g.addr pages
  obtain ⟨r,hr,_,part,_⟩ := inv.1.layout.slot_region slot
  have lo := Nat.le_trans part.2 (inv.1.regionsLow r hr)
  change g.addr.toNat+metaBytes≤Memory.userLimit at lo
  have sub := struct_sub lo (o:=32) (n:=8) (by decide)
  have off : (g.addr+32).toNat=g.addr.toNat+32 := toNat_add_small (a:=g.addr) (c:=32) (by unfold metaBytes Memory.userLimit at lo; omega)
  have left : Within (g.addr,16) (g.addr,40) := ⟨Nat.le_refl _,by dsimp; omega⟩
  refine ⟨(kept.load_disj inj (Nat.le_trans left.2 lo) (mappedInput_apart inv slot
    (.inl (by change g.addr.toNat+16≤(g.addr+32).toNat; omega))
    (NumDisjoint.within left ⟨Nat.le_refl _,Nat.le_refl _⟩ (inv.1.layout.slot_ctx slot)))).trans zero,?_,?_⟩
  · exact (kept.load_disj inj rd.1 (mappedInput_apart inv slot
      (NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (sub.trans part) (apartRegions r hr)) apartCtx)).trans spill
  · intro i idx
    have f : (⟨g.slotStart i-4,1,0⟩ : Field)∈HeapState.groupFieldsOf g := by
      apply List.mem_append_right
      apply List.mem_map.mpr
      exact ⟨i,List.mem_range.mpr (by omega),rfl⟩
    have win := back.withinField inv.1.layout f
    apply (bounds i idx).of_kept inj kept
    exact mappedInput_apart inv slot (NumDisjoint.within win sub (back.apartMeta inv.1.layout slot))
      (NumDisjoint.within win ⟨Nat.le_refl _,Nat.le_refl _⟩ (back.apartCtx inv.1.layout))

end ProvableZdr.Mallocng.AllocSlot
