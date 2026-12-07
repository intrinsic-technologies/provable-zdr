import ProvableZdr.Mallocng.AllocSlot.InitBoundaries
import ProvableZdr.Mallocng.AllocSlot.NewGroupQueue

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective NumDisjoint KeptBytes Range)

/-- The distinct, issued meta joins the model after its fields have been
initialized and before queueing writes its self-links and class head. -/
def consGroup (H : HeapState) (g : Meta) : HeapState := {H with metas:=g::H.metas}

theorem emptySlotsOfFresh {E H g} (wf : HeapWF E H) (fresh : g ∉ H.metaAddrs) : H.slotsOf g=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro s hs
  obtain ⟨member,eq⟩ := List.mem_filter.mp hs
  obtain ⟨p,inHeap,owner,_⟩ := wf.slotOk s member
  exact fresh (List.mem_map.mpr ⟨p,inHeap,owner.trans (beq_iff_eq.mp eq)⟩)

theorem consGroup_tail {H g} (empty : H.slotsOf g.addr=[]) : (consGroup H g).tailFields=H.tailFields := by
  change (H.slotsOf g.addr).flatMap (HeapState.tailFieldsOf g) ++ H.tailFields=H.tailFields
  rw [empty]; rfl

theorem consGroup_fields {H g} (empty : H.slotsOf g.addr=[]) {f} :
    f∈(consGroup H g).fields ↔ f∈H.fields ∨ f∈HeapState.metaFieldsOf g ∨ f∈HeapState.groupFieldsOf g := by
  have m : (consGroup H g).metaFields=HeapState.metaFieldsOf g++H.metaFields := rfl
  have h : (consGroup H g).groupFields=HeapState.groupFieldsOf g++H.groupFields := rfl
  simp only [HeapState.fields,m,h,consGroup_tail empty,List.mem_append]
  simp only [show (consGroup H g).ctxFields=H.ctxFields from rfl,
    show (consGroup H g).areaFields=H.areaFields from rfl,
    show (consGroup H g).freeMetaFields=H.freeMetaFields from rfl,
    show (consGroup H g).slotFields=H.slotFields from rfl]
  grind only

theorem consGroup_zone {H g} (empty : H.slotsOf g.addr=[]) {f} :
    f∈(consGroup H g).groupZoneFields ↔ f∈H.groupZoneFields ∨ f∈HeapState.groupFieldsOf g := by
  have h : (consGroup H g).groupFields=HeapState.groupFieldsOf g++H.groupFields := rfl
  simp only [HeapState.groupZoneFields,h,consGroup_tail empty,List.mem_append]
  simp only [show (consGroup H g).slotFields=H.slotFields from rfl]
  grind only

theorem consGroup_mem {E H g m} (mem : HeapMem E m H) (empty : H.slotsOf g.addr=[])
    (metaOk : ∀ f∈HeapState.metaFieldsOf g, f.Holds m) (groupOk : ∀ f∈HeapState.groupFieldsOf g,f.Holds m) :
    HeapMem E m (consGroup H g) := by
  refine ⟨?_,mem.rw,mem.ctxRW⟩
  intro f hf
  rcases (consGroup_fields empty).mp hf with old|h|h
  · exact mem.fields _ old
  · exact metaOk _ h
  · exact groupOk _ h

/-- The interim model has a full layout as soon as the new group lies in
one of the heap's mapped group regions. Its null links can now be published. -/
theorem consGroup_layout {E H g} (hl : HeapLayout E H) (issued : H.Issued g.addr)
    (fresh : g.addr∉H.metaAddrs++H.freeAddrs) (empty : H.slotsOf g.addr=[])
    (zone : ∀ f∈HeapState.groupFieldsOf g, ∃ r∈H.regions, (∃ o,r.kind=.group o) ∧ Within f.range r.range) :
    HeapLayout E (consGroup H g) := by
  refine ⟨hl.areaAligned,hl.areaRegion,?_,List.nodup_cons.mpr ⟨fresh,hl.metasNodup⟩,
    hl.regionsDisjoint,hl.regionsLow,hl.regionsForeign,hl.regionsCtx,?_,hl.staticApart⟩
  · intro a ha
    change a∈g.addr::(H.metaAddrs++H.freeAddrs) at ha
    rcases List.mem_cons.mp ha with rfl|old
    · exact issued
    · exact hl.issued _ old
  · intro f hf
    rcases (consGroup_zone empty).mp hf with old|new
    · exact hl.groupZone _ old
    · exact zone _ new

end ProvableZdr.Mallocng.AllocSlot
