import ProvableZdr.Mallocng.AllocSlot.PublishedFields

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (NumDisjoint)

theorem HasBacking.of_member {E H g} (wf : HeapWF E H) (hg : g∈H.metas) : HasBacking H g := by
  obtain ⟨r,_,prov,region,within⟩ := wf.groupRoot g hg
  exact ⟨_,region,⟨r.addr,rfl⟩,within⟩

private theorem headerSub (g : Meta) : Within (g.group,8) g.extent :=
  ⟨Nat.le_refl _,by dsimp only [Meta.extent]; omega⟩

private theorem ownHeader {E H g f} (back : HasBacking H g) (hl : HeapLayout E H) (hf : f∈HeapState.groupFieldsOf g) :
    f=⟨g.group,8,g.addr⟩ ∨ NumDisjoint f.range (g.group,8) := by
  have hi := back.low hl
  simp only [HeapState.groupFieldsOf,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,List.mem_range] at hf
  rcases hf with (rfl|rfl)|⟨i,idx,rfl⟩
  · exact .inl rfl
  · have n : (g.group+8).toNat=g.group.toNat+8 := toNat_add_small (c:=8) (by unfold Memory.userLimit at hi; omega)
    exact .inr (.inr (by dsimp only [Field.range]; omega))
  · have st := sentinelNat hi (show i≤g.lastIdx+1 by omega)
    exact .inr (.inr (by dsimp only [Field.range]; omega))

theorem singleton_headerExcl {E H g} (wf : HeapWF E H) (slot : AreaSlot H g.addr) (back : HasBacking H g)
    (sep : GroupApart H g) (empty : H.slotsOf g.addr=[]) {x : Meta} (hx : x∈(singletonHeap H g).metas)
    {f} (hf : f∈(singletonHeap H g).fields) : f=⟨x.group,8,x.addr⟩ ∨ NumDisjoint f.range (x.group,8) := by
  change x∈selfLinked g::H.metas at hx
  have kind (y : Meta) (hy : HasBacking H y) (ctx : f∈(singletonHeap H g).ctxFields) :
      NumDisjoint f.range (y.group,8) :=
    NumDisjoint.within (ctxField_within ctx) (headerSub y) (hy.apartCtx wf.layout).symm
  have metaRange (h : f∈HeapState.metaFieldsOf (selfLinked g)) : Within f.range (g.addr,metaBytes) :=
    metaField_within (g:=selfLinked g) (wf.layout.slot_low slot) h
  rcases List.mem_cons.mp hx with rfl|old
  · rcases singleton_fields empty hf with h|ctx|m|gr
    · exact .inr (NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (show Within (g.group,8) (g.group,9) from
        ⟨Nat.le_refl _,by dsimp only; omega⟩) (sep.header _ h))
    · exact .inr (kind g back ctx)
    · exact .inr (NumDisjoint.within (metaRange m) (headerSub _) (back.apartMeta wf.layout slot).symm)
    · exact ownHeader back wf.layout gr
  · rcases singleton_fields empty hf with h|ctx|m|gr
    · exact wf.headerExcl _ old _ h
    · exact .inr (kind x (.of_member wf old) ctx)
    · have site : (⟨x.group,8,x.addr⟩ : Field)∈H.groupZoneFields := by
        unfold HeapState.groupZoneFields HeapState.groupFields
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨x,old,List.mem_append_left _ List.mem_cons_self⟩))
      exact .inr (NumDisjoint.within (metaRange m) ⟨Nat.le_refl _,Nat.le_refl _⟩ (wf.layout.slot_groupZone slot site).symm)
    · exact .inr (NumDisjoint.within (back.withinField wf.layout gr) ⟨Nat.le_refl _,Nat.le_refl _⟩ (sep.backs x old).symm)

end ProvableZdr.Mallocng.AllocSlot
