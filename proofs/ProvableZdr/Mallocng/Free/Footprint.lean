import ProvableZdr.Mallocng.PureFrame

/-! Byte frames for stores to the scratch window and the allocator's metadata. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs Range NumDisjoint KeptBytes AllInjective)

/-- The two externally owned words must survive all stores to heap regions and the context. -/
structure BoundaryApart (c : HeapCall) : Prop where
  tlsRegions : ∀ r ∈ c.H.regions, NumDisjoint (c.tp,8) r.range
  returnRegions : ∀ r ∈ c.H.regions, NumDisjoint (c.call.rsp,8) r.range
  tlsCtx : NumDisjoint (c.tp,8) (ctxAddr,ctxSize)
  returnCtx : NumDisjoint (c.call.rsp,8) (ctxAddr,ctxSize)

def PureWrite (c : HeapCall) (w : Range) : Prop :=
  LocalWrite c freeScratch w

theorem header_metaWrite {E H s} (wf : HeapWF E H) (slot : s ∈ H.slots) {w}
    (hw : w ∈ headerWrites s.ptr) : MetaWrite H w := by
  refine ⟨header_regions wf slot w hw, fun a ha => ?_⟩
  simp only [headerWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact wf.allocsApart a ha ⟨_,1,s.hdr.setWidth 64⟩ (HeapState.mem_fields_slot slot (by simp [HeapState.slotFieldsOf]))
  · exact wf.allocsApart a ha ⟨_,2,BitVec.ofNat 64 s.offset⟩ (HeapState.mem_fields_slot slot (by simp [HeapState.slotFieldsOf]))

theorem mask_metaWrite {E H g} (wf : HeapWF E H) (hm : g ∈ H.metas) : MetaWrite H (g.addr + 28,4) := by
  let f : Field := ⟨g.addr + 28,4,g.freed.setWidth 64⟩
  have mem : f ∈ HeapState.metaFieldsOf g := by simp [f,HeapState.metaFieldsOf]
  have ha : g.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_left _ (List.mem_map_of_mem hm)
  obtain ⟨r, hr, kind, inside, _⟩ := wf.layout.struct_within ha
  exact ⟨⟨r, hr, by rw [kind]; rfl, (metaField_within (wf.layout.struct_low ha) mem).trans inside⟩,
    fun a h => wf.allocsApart a h f (HeapState.mem_fields_meta hm mem)⟩

theorem save_inside {c : HeapCall} (pre : HeapPre c c.call.args c.call.mem freeScratch none) {w}
    (hw : w ∈ saveWrites c.call.rsp) : Within w (scratchBase c freeScratch,freeScratch) := by
  simp only [saveWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> exact stack_within pre (by decide) (by decide)

theorem pure_writable {c : HeapCall} (pre : HeapPre c c.call.args c.call.mem freeScratch none) {w}
    (zone : PureWrite c w) : Writable c.E.code c.call.mem w.1 w.2 := by
  rcases zone with h | h | h
  · exact pre.stack.2.2.sub h.1 h.2
  · exact pre.inv.2.1.ctxRW.2.sub h.1 h.2
  · obtain ⟨r, hr, kind, sub⟩ := h.region
    exact (pre.inv.2.1.rw r hr kind).2.sub sub.1 sub.2

theorem pure_tls {c : HeapCall} (pre : HeapPre c c.call.args c.call.mem freeScratch none)
    (bound : BoundaryApart c) {w} (zone : PureWrite c w) : NumDisjoint (c.tp,8) w := by
  have same (r : Range) : Within r r := ⟨Nat.le_refl _, Nat.le_refl _⟩
  rcases zone with h | h | h
  · apply NumDisjoint.within (same _) (s := (scratchBase c freeScratch,freeScratch+8)) _ pre.tlsApart.1
    exact ⟨h.1, by have := h.2; dsimp only at *; omega⟩
  · exact NumDisjoint.within (same _) h bound.tlsCtx
  · obtain ⟨r, hr, _, sub⟩ := h.region
    exact NumDisjoint.within (same _) sub (bound.tlsRegions r hr)

theorem pure_keep {c : HeapCall} (pre : HeapPre c c.call.args c.call.mem freeScratch none)
    {a w} (ha : a ∈ c.keep) (zone : PureWrite c w) : NumDisjoint a w := by
  have h := pre.keepApart a ha
  have refl : Within a a := ⟨Nat.le_refl _, Nat.le_refl _⟩
  rcases zone with sub | sub | m
  · exact NumDisjoint.within refl sub (h.2.2 _ (by simp [scratch]))
  · exact NumDisjoint.within refl sub h.2.1
  · obtain ⟨r, hr, _, sub⟩ := m.region
    exact NumDisjoint.within refl sub (h.1 r hr)

theorem pure_alloc {c : HeapCall} (pre : HeapPre c c.call.args c.call.mem freeScratch none)
    {a w} (ha : a ∈ c.H.allocs) (zone : PureWrite c w) : NumDisjoint a w := by
  obtain ⟨r, hr, _, lo, hi⟩ := pre.inv.1.allocsGroup a ha
  have sub : Within a r.range := ⟨lo,hi⟩
  rcases zone with h | h | h
  · exact NumDisjoint.within sub h ((pre.scratchApart _ (by simp [scratch])).2.1 r hr)
  · exact NumDisjoint.within sub h (pre.inv.1.regionsCtx r hr)
  · exact h.allocs a ha

theorem pure_post {c : HeapCall} {Rule H' o W}
    (pre : HeapPre c c.call.args c.call.mem freeScratch none) (bound : BoundaryApart c)
    (kb : KeptBytes c.call.mem o.store W) (writes : ∀ w ∈ W, PureWrite c w)
    (back : c.call.Returns o) (df : o.values[22] = c.call.args[22]) (inv : HeapInv c.E o.store H')
    (regions : H'.regions = c.H.regions) (base : H'.dataBase = c.H.dataBase)
    (init : H'.ctx.initDone = c.H.ctx.initDone)
    (charge : H'.dataPages = c.H.dataPages)
    (allocs : H'.allocs = c.H.allocs.filter (·.1 != word c.call.args 7)) : (freeSpec Rule).post c o [] := by
  obtain ⟨post, all⟩ := pre.localPost back df inv regions base (fun z => ⟨init ▸ z,fun _ h => regions ▸ h⟩) charge kb writes
  refine ⟨by constructor <;> simp, H', post, allocs, ?_⟩
  intro a ha
  exact all a (List.mem_filter.mp (allocs ▸ ha)).1

end ProvableZdr.Mallocng.Free
