import ProvableZdr.Mallocng.VacantRange
import ProvableZdr.Mallocng.AllocMeta.Frame

/-! Fields contributed by an occupied allocator slot, and the location of its three in-band header fields. -/

namespace ProvableZdr.Mallocng
open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint)

def HeapState.addSlot (H : HeapState) (s : Slot) : HeapState := { H with slots := s :: H.slots }

theorem HeapState.addSlot_allocs {H : HeapState} {s : Slot} {n : Nat} (live : s.occ = .user n) :
    (H.addSlot s).allocs = (s.ptr, n) :: H.allocs := by simp [addSlot, allocs, live]

theorem HeapState.addSlot_tailCases {E H s g f} (wf : HeapWF E H) (hg : g ∈ H.metas) (owner : g.addr = s.owner)
    (hf : f ∈ (H.addSlot s).tailFields) : f ∈ H.tailFields ∨ f ∈ HeapState.tailFieldsOf g s := by
  obtain ⟨h, hh, rows⟩ := List.mem_flatMap.mp hf
  obtain ⟨t, ht, field⟩ := List.mem_flatMap.mp rows
  obtain ⟨mem, own⟩ := List.mem_filter.mp ht
  rcases List.mem_cons.mp mem with rfl | mem
  · obtain rfl := wf.layout.meta_unique hg hh ((beq_iff_eq.mp own).symm.trans owner.symm)
    exact .inr field
  · exact .inl (List.mem_flatMap.mpr ⟨h, hh, List.mem_flatMap.mpr ⟨t, List.mem_filter.mpr ⟨mem, own⟩, field⟩⟩)

theorem HeapState.addSlot_zoneCases {E H s g f} (wf : HeapWF E H) (hg : g ∈ H.metas) (owner : g.addr = s.owner)
    (hf : f ∈ (H.addSlot s).groupZoneFields) :
    f ∈ H.groupZoneFields ∨ f ∈ HeapState.slotFieldsOf s ∨ f ∈ HeapState.tailFieldsOf g s := by
  simp only [HeapState.groupZoneFields, List.mem_append] at hf ⊢
  rcases hf with (group | slot) | tail
  · exact .inl (.inl (.inl group))
  · change f ∈ HeapState.slotFieldsOf s ++ H.slotFields at slot
    exact (List.mem_append.mp slot).elim (fun h => .inr (.inl h)) (fun h => .inl (.inl (.inr h)))
  · exact (HeapState.addSlot_tailCases wf hg owner tail).elim (fun h => .inl (.inr h)) (fun h => .inr (.inr h))

theorem HeapState.addSlot_fieldCases {E H s g f} (wf : HeapWF E H) (hg : g ∈ H.metas) (owner : g.addr = s.owner)
    (hf : f ∈ (H.addSlot s).fields) :
    f ∈ H.fields ∨ f ∈ HeapState.slotFieldsOf s ∨ f ∈ HeapState.tailFieldsOf g s := by
  simp only [HeapState.fields, List.mem_append] at hf ⊢
  rcases hf with (old | slot) | tail
  · exact .inl (.inl (.inl old))
  · change f ∈ HeapState.slotFieldsOf s ++ H.slotFields at slot
    exact (List.mem_append.mp slot).elim (fun h => .inr (.inl h)) (fun h => .inl (.inl (.inr h)))
  · exact (HeapState.addSlot_tailCases wf hg owner tail).elim (fun h => .inl (.inr h)) (fun h => .inr (.inr h))

/-- Each new slot-header field lies before the pointer. The permanent byte
at an unshifted slot start already belongs to the heap. -/
theorem SlotGeom.headerFieldSite {E H p s} (geom : SlotGeom p s) (wf : HeapWF E H) (hp : p∈H.metas)
    {f : Field} (field : f∈HeapState.slotFieldsOf s) :
    (f∈H.fields ∨ SlotInterior p s.idx f.range) ∧ f.addr.toNat+f.width≤s.ptr.toNat := by
  have ptr := geom.ptrNat wf hp
  obtain ⟨beginAt,endBound⟩ := geom.inSlot
  have sub4 : (s.ptr-4).toNat=s.ptr.toNat-4 := by bv_omega
  have sub3 : (s.ptr-3).toNat=s.ptr.toNat-3 := by bv_omega
  have sub2 : (s.ptr-2).toNat=s.ptr.toNat-2 := by bv_omega
  simp only [HeapState.slotFieldsOf,List.mem_cons,List.not_mem_nil,or_false] at field
  rcases field with rfl|rfl|rfl
  · refine ⟨?_,by dsimp only; omega⟩
    by_cases start : s.ptr=p.slotStart s.idx
    · left
      apply HeapState.mem_fields_group hp
      rw [start]
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨_,List.mem_range.mpr (by have := geom.idxLe;omega),rfl⟩
    · right
      have st := wf.slotStartNat hp (Nat.le_trans geom.idxLe (Nat.le_succ _))
      have ne : s.ptr.toNat≠(p.slotStart s.idx).toNat := fun eq => start (BitVec.eq_of_toNat_eq eq)
      constructor <;> dsimp only [Field.range] <;> omega
  all_goals exact ⟨.inr (by constructor <;> dsimp only [Field.range] <;> omega),by dsimp only; omega⟩

end ProvableZdr.Mallocng
