import ProvableZdr.Mallocng.AllocSlot.ActiveField

/-! Realising the single active-index store in the abstract heap. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint AllInjective KeptBytes)

def withActiveAt (a : BitVec 64) (b : BitVec 8) (x : Meta) : Meta :=
  {x with activeByte := if x.addr = a then b else x.activeByte}

def activeState (H : HeapState) (g : Meta) (b : BitVec 8) : HeapState :=
  H.updMetas (withActiveAt g.addr b)

theorem activeState_metaAddrs (H : HeapState) (g : Meta) (b : BitVec 8) :
    (activeState H g b).metaAddrs = H.metaAddrs := by
  simp [activeState, HeapState.metaAddrs, HeapState.updMetas, List.map_map, Function.comp_def, withActiveAt]

private theorem activeState_other (H : HeapState) (g : Meta) (b : BitVec 8) :
    otherFields (activeState H g b) = otherFields H := by
  simp only [otherFields, activeState, HeapState.updMetas, HeapState.metaFields, HeapState.tailFields, List.flatMap_map]
  rfl

def indexField (g : Meta) (b : BitVec 8) : Field := ⟨g.group + 8, 1, b.setWidth 64⟩

private theorem groupFields_cases {g f} (b : BitVec 8)
    (hf : f ∈ HeapState.groupFieldsOf {g with activeByte := b}) :
    f = indexField g b ∨ f ∈ HeapState.groupFieldsOf g := by
  simp only [HeapState.groupFieldsOf, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
  rcases hf with (back | active) | check
  · exact Or.inr (Or.inl (Or.inl back))
  · exact Or.inl active
  · exact Or.inr (Or.inr check)

theorem activeState_fields {E H g f} (wf : HeapWF E H) (hg : g ∈ H.metas) (b : BitVec 8)
    (hf : f ∈ (activeState H g b).fields) :
    f = indexField g b ∨ (f ∈ H.fields ∧ NumDisjoint f.range (g.group + 8,1)) := by
  rcases mem_fields_iff_group_or_other.mp hf with header | other
  · obtain ⟨y, hy, fy⟩ := List.mem_flatMap.mp header
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    by_cases at_ : x.addr = g.addr
    · have same := wf.layout.meta_unique hg hx at_
      subst x
      have y : withActiveAt g.addr b g = {g with activeByte := b} := by simp [withActiveAt]
      rw [y] at fy
      by_cases eq : f = indexField g b
      · exact Or.inl eq
      exact Or.inr ⟨HeapState.mem_fields_group hg ((groupFields_cases b fy).resolve_left eq),
        (groupField_apart wf hg hg b fy).resolve_left (fun h => eq h.2)⟩
    · have y : withActiveAt g.addr b x = x := by simp [withActiveAt, at_]
      rw [y] at fy
      have ne : x ≠ g := fun eq => at_ (eq ▸ rfl)
      exact Or.inr ⟨HeapState.mem_fields_group hx fy, (groupField_apart wf hg hx x.activeByte fy).resolve_left
        (fun h => ne h.1)⟩
  · rw [activeState_other] at other
    exact Or.inr ⟨mem_fields_iff_group_or_other.mpr (Or.inr other), otherFields_active_apart wf hg other⟩

theorem activeState_zone {H g b f} (hf : f ∈ (activeState H g b).groupZoneFields) :
    ∃ old ∈ H.groupZoneFields, f.range = old.range := by
  simp only [HeapState.groupZoneFields, List.mem_append] at hf ⊢
  rcases hf with (header | slot) | tail
  · obtain ⟨y, hy, fy⟩ := List.mem_flatMap.mp header
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    rcases groupFields_cases (g := x) (if x.addr = g.addr then b else x.activeByte) fy with idx | old
    · refine ⟨indexField x x.activeByte, Or.inl (Or.inl (List.mem_flatMap.mpr ⟨x,hx,?_⟩)), ?_⟩
      · simp [indexField, HeapState.groupFieldsOf]
      · rw [idx]; rfl
    · exact ⟨f, Or.inl (Or.inl (List.mem_flatMap.mpr ⟨x, hx, old⟩)), rfl⟩
  · exact ⟨f, Or.inl (Or.inr slot), rfl⟩
  · have unchanged : (activeState H g b).tailFields = H.tailFields := by
      simp only [activeState, HeapState.updMetas, HeapState.tailFields, List.flatMap_map]; rfl
    exact ⟨f, Or.inr (unchanged ▸ tail), rfl⟩

/-- The physical active-byte write realises the updated meta, preserving every
other field, including user-allocation tail words. -/
theorem activeState_mem {E H g m} (wf : HeapWF E H) (mem : HeapMem E m H) (inj : AllInjective m)
    (hg : g ∈ H.metas) (b : BitVec 8) : HeapMem E (memStore m (g.group + 8) b) (activeState H g b) := by
  let old := indexField g g.activeByte
  have zone : old ∈ H.groupZoneFields := List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨g, hg, by simp [old, indexField, HeapState.groupFieldsOf]⟩))
  obtain ⟨r, hr, ⟨o, kind⟩, lo, high⟩ := wf.groupZone old zone
  obtain ⟨rd, wr⟩ := mem.rw r hr (by rw [kind]; rfl)
  have rByte : Readable m (g.group + 8) 1 := rd.sub lo high
  have wByte : Writable E.code m (g.group + 8) 1 := wr.sub lo high
  refine ⟨fun f hf => ?_, fun r hr k => ⟨Readable.memStore (mem.rw r hr k).1 _ _,
    Writable.memStore (mem.rw r hr k).2 _ _⟩,
    ⟨Readable.memStore mem.ctxRW.1 _ _, Writable.memStore mem.ctxRW.2 _ _⟩⟩
  rcases activeState_fields wf hg b hf with rfl | ⟨oldField, apart⟩
  · change Readable _ (g.group + 8) 1 ∧ memLoad _ (g.group + 8) 8 = (b.setWidth 64).setWidth 8
    refine ⟨Readable.memStore rByte _ _, ?_⟩
    simpa using (memLoad_memStore_kernel E.code m (g.group + 8) (by decide) (by decide) b wByte)
  · apply (mem.fields f oldField).of_kept inj (KeptBytes.store m (g.group + 8) b)
    intro w hw
    have eq := List.mem_singleton.mp hw
    subst w
    exact ⟨rByte.1, apart⟩

end ProvableZdr.Mallocng.AllocSlot
