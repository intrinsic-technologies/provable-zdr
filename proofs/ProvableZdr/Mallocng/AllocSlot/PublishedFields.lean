import ProvableZdr.Mallocng.AllocSlot.PublishedRing

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (NumDisjoint Range)

theorem singleton_fields {H g f} (empty : H.slotsOf g.addr=[]) (hf : f∈(singletonHeap H g).fields) :
    f∈H.fields ∨ f∈(singletonHeap H g).ctxFields ∨ f∈HeapState.metaFieldsOf (selfLinked g) ∨ f∈HeapState.groupFieldsOf g := by
  rcases HeapState.mem_fields_setRing hf with ctx|other
  · exact .inr (.inl ctx)
  · rcases (consGroup_fields (g:=selfLinked g) empty).mp (HeapState.fieldsWithout_sub other) with h|h|h
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

/-- A new group header has no aliases among existing fields. Its extent
avoids all existing live buffers and other groups' back-pointers. A child's
last boundary may still coincide with its parent's last boundary. -/
structure GroupApart (H : HeapState) (g : Meta) : Prop where
  header : ∀ f∈H.fields, NumDisjoint f.range (g.group,9)
  users : ∀ a∈H.allocs, NumDisjoint a g.extent
  backs : ∀ x∈H.metas, NumDisjoint (x.group,8) g.extent

private theorem allocSlotApart {E H} {g : Meta} (wf : HeapWF E H) (slot : AreaSlot H g.addr) {a} (ha : a∈H.allocs) :
    NumDisjoint a (g.addr,metaBytes) := by
  obtain ⟨r,hr,⟨o,group⟩,al,ar⟩ := wf.allocsGroup a ha
  obtain ⟨t,ht,kind,within,_⟩ := wf.layout.slot_region slot
  have diff : r≠t := by intro e; rw [e,kind] at group; contradiction
  exact NumDisjoint.within (show Within a r.range from ⟨al,ar⟩) within (wf.layout.regions_disjoint hr ht diff)

theorem singleton_allocsApart {E H g} (wf : HeapWF E H) (slot : AreaSlot H g.addr) (back : HasBacking H g)
    (sep : GroupApart H g) (empty : H.slotsOf g.addr=[]) {a} (ha : a∈H.allocs) {f}
    (hf : f∈(singletonHeap H g).fields) : NumDisjoint a f.range := by
  rcases singleton_fields empty hf with old|ctx|m|gr
  · exact wf.allocsApart _ ha _ old
  · obtain ⟨r,hr,_,left,right⟩ := wf.allocsGroup a ha
    exact NumDisjoint.within (show Within a r.range from ⟨left,right⟩) (ctxField_within ctx) (wf.regionsCtx _ hr)
  · exact NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩
      (metaField_within (g:=selfLinked g) (wf.layout.slot_low slot) m) (allocSlotApart (g:=g) wf slot ha)
  · exact NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (back.withinField wf.layout gr) (sep.users _ ha)

end ProvableZdr.Mallocng.AllocSlot
