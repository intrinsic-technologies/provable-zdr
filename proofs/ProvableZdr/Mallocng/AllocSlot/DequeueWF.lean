import ProvableZdr.Mallocng.NtfWF
import ProvableZdr.Mallocng.AllocMeta.Model

/-! Removing a full head keeps its group and occupied slots in the heap. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (NumDisjoint)

private theorem dequeue_fields {H : HeapState} {g : Meta} {f : Field}
    (hf : f ∈ (dequeueState H g).fields) :
    f ∈ H.fields ∨ f ∈ (dequeueState H g).ctxFields ∨
      ∃ x ∈ H.metas, f ∈ HeapState.metaFieldsOf (dequeueMeta g x) := by
  let H₀ := H.setRing g.sc ((H.rings g.sc).erase g.addr)
  change f ∈ (H₀.updMetas (dequeueMeta g)).fields at hf
  unfold HeapState.fields at hf ⊢
  rw [HeapState.groupFields_updMetas (dequeueMeta_shape g),
    HeapState.tailFields_updMetas (dequeueMeta_shape g)] at hf
  simp only [List.mem_append] at hf ⊢
  rcases hf with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · exact .inl (by simp only [h, true_or])
  · exact .inl (by simp only [h, or_true, true_or])
  · exact .inr (.inl h)
  · change f ∈ H.areaFields at h
    exact .inl (by simp only [h, or_true, true_or])
  · obtain ⟨y, hy, field⟩ := List.mem_flatMap.mp h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact .inr (.inr ⟨x, hx, field⟩)
  · change f ∈ H.freeMetaFields at h
    exact .inl (by simp only [h, or_true, true_or])
  · change f ∈ H.groupFields at h
    exact .inl (by simp only [h, or_true, true_or])
  · change f ∈ H.slotFields at h
    exact .inl (by simp only [h, or_true, true_or])
  · change f ∈ H.tailFields at h
    exact .inl (by simp only [h, or_true])

/-- The exhausted head may leave the ring with all occupied slots, including nested
groups, still present. Non-head members retain their freed masks until activation. -/
theorem dequeue_wf {E H g rest} (wf : HeapWF E H) (hg : g ∈ H.metas)
    (head : H.rings g.sc = g.addr :: rest) (avail : g.avail = 0) (freed : g.freed = 0) :
    HeapWF E (dequeueState H g) := by
  let X := dequeueState H g
  let R := dropMeta (unring H g) g
  let φ := dequeueMeta g
  have shape := dequeueMeta_shape g
  have masks := dequeueMeta_masks g
  have lay := wf.layout.dequeued g
  have ring (sc : Nat) : R.rings sc = X.rings sc := rings_release wf hg sc
  have rings : R.rings = X.rings := funext ring
  have ringed : R.ringed = X.ringed := by simp only [HeapState.ringed, rings]
  have sub (sc : Nat) : (X.rings sc).Sublist (H.rings sc) := by
    change (if sc = g.sc then (H.rings g.sc).erase g.addr else H.rings sc).Sublist _
    split
    · rename_i eq; subst sc; exact List.erase_sublist
    · exact .refl _
  have groupField (x : Meta) (hx : x ∈ H.metas) :
      ∃ r ∈ H.regions, (∃ o, r.kind = .group o) ∧ Within (x.group, 8) r.range := by
    obtain ⟨r, hr, kind, inside, _⟩ := Ntf.group_region wf.layout hx
    exact ⟨r, hr, kind, inside⟩
  change HeapWF E X
  refine ⟨wf.init, fun h => absurd ((wf.empty h).2.1 ▸ hg) List.not_mem_nil,
    lay.areaAligned, lay.areaRegion, wf.areasNodup, lay.issued, lay.metasNodup,
    wf.availCount, wf.availMeta, ?_, wf.boundsMap φ (fun x => (shape x).word),
    wf.reuseMap φ (fun x _ safe => safe.of_masks (shape x) (masks x).1 (masks x).2), fun _ hx => groupOk_upd shape wf hx, ?_, wf.slotKeys,
    fun sc a ha => ringClass_upd shape wf sc a ((sub sc).subset ha), ?_, wf.freeLinked,
    (flatMap_sublist (fun sc _ => sub sc)).nodup wf.ringsNodup, ?_, ?_, ?_,
    wf.reserve, wf.reserveAligned, wf.brkOk, lay.regionsDisjoint, lay.regionsLow,
    lay.regionsForeign, wf.regionsCode, lay.regionsCtx, ?_, wf.allocsGroup,
    lay.groupZone, ?_, lay.staticApart, wf.regionsPos, wf.regionsAboveZero, wf.regionsBelowTaskSize⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨last, cls, free, ok, large⟩ := wf.metaOk x hx
    have sh := shape x
    simp only [sh.sc, sh.freeable, sh.lastIdx, sh.maplen]
    exact ⟨last, cls, free, MasksOk.congr sh (masks x).1 (masks x).2 ok, large⟩
  · intro sl hs
    obtain ⟨x, hx, owner, geom⟩ := wf.slotOk sl hs
    exact ⟨φ x, List.mem_map_of_mem hx, (shape x).addr.trans owner,
      geom.congr (shape x) (by rw [(masks x).1]; exact geom.availClear)
        (by rw [(masks x).2]; exact geom.freedClear)⟩
  · intro sc i hi
    have eq : (dropMeta (unring H g) g).rings sc = X.rings sc := ring sc
    obtain ⟨y, hy, addr, prev, next⟩ := ringLinked_release wf hg sc i (eq ▸ hi)
    simp only [eq] at addr prev next
    obtain ⟨x, rel⟩ := rel_of_mem wf hg hy
    exact ⟨φ x, List.mem_map_of_mem rel.mem, (shape x).addr.trans (rel.shape.addr.symm.trans addr),
      rel.prev.symm.trans prev, rel.next.symm.trans next⟩
  · intro sc a ha y hy addr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have old : a ∈ (H.rings sc).tail := by
      change a ∈ (if sc = g.sc then (H.rings g.sc).erase g.addr else H.rings sc).tail at ha
      split at ha
      · rename_i eq; subst sc; exact erase_tail_sub ha
      · exact ha
    obtain ⟨a0, f0⟩ := wf.ringTail sc a old x hx ((shape x).addr.symm.trans addr)
    exact ⟨(masks x).1.trans a0, (masks x).2 ▸ f0⟩
  · intro sc
    exact Nat.le_trans ((sub sc).filter _).length_le (ringPartial_upd shape wf sc)
  · intro y hy off
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    by_cases same : x.addr = g.addr
    · obtain rfl := wf.layout.meta_unique hg hx same
      simp [dequeueMeta, avail, freed]
    · have old : x.addr ∉ H.ringed := fun h =>
        off ((shape x).addr ▸ ringed ▸ ringed_release wf hg h same)
      have mem : g.addr ∈ H.rings g.sc := head ▸ List.mem_cons_self
      have cls := (wf.ringClass _ _ mem).1
      obtain ⟨p, n⟩ := (wf.neighbours hg).1 mem
      have ne (a) (ha : a ∈ H.rings g.sc) : x.addr ≠ a :=
        fun eq => old (eq ▸ mem_ringed cls ha)
      rw [dequeueMeta_other (ne _ p) (ne _ n) same]
      exact wf.offRing x hx old
  · intro al hal f hf
    rcases dequeue_fields hf with old | ctx | ⟨x, hx, field⟩
    · exact wf.allocsApart al hal f old
    · obtain ⟨f₀, h₀, eq⟩ := ctxField_range (H := H) ctx
      rw [← eq]; exact wf.allocsApart al hal f₀ (HeapState.ctx_mem_fields h₀)
    · have fr : f.range ∈ (HeapState.metaFieldsOf x).map Field.range := by
        rw [← metaFieldsOf_ranges (shape x).addr]; exact List.mem_map_of_mem field
      obtain ⟨f₀, h₀, eq⟩ := List.mem_map.mp fr
      rw [← eq]; exact wf.allocsApart al hal f₀ (HeapState.mem_fields_meta hx h₀)
  · intro y hy f hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    rw [(shape x).group, (shape x).addr]
    rcases dequeue_fields hf with old | ctx | ⟨z, hz, field⟩
    · exact wf.headerExcl x hx f old
    · obtain ⟨r, hr, _, inside⟩ := groupField x hx
      exact .inr (NumDisjoint.within (ctxField_within ctx) inside (wf.regionsCtx r hr).symm)
    · obtain ⟨r, hr, ⟨o, group⟩, inside⟩ := groupField x hx
      have za : z.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_left _ (List.mem_map_of_mem hz)
      obtain ⟨v, hv, area, withinMeta, _⟩ := wf.layout.struct_within za
      have distinct : v ≠ r := by rintro rfl; rw [area] at group; cases group
      have withinField : Within f.range (z.addr, metaBytes) := by
        rw [← (shape z).addr]
        exact metaField_within (by rw [(shape z).addr]; exact wf.layout.struct_low za) field
      exact .inr (NumDisjoint.within (Within.trans withinField withinMeta) inside
        (wf.layout.regions_disjoint hv hr distinct))

end ProvableZdr.Mallocng.AllocSlot
