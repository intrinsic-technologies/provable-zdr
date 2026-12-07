import ProvableZdr.Mallocng.Free.Mask

/-! The two header writes and the dispatch on the group's free-slot masks. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe AllInjective KeptBytes NumDisjoint)

def HeaderExclusive (H : HeapState) (p : BitVec 64) :=
  ∀ f ∈ (dropUser H p).fields, NumDisjoint f.range (p - 3, 3)

def headerWrites (p : BitVec 64) : List ProvableZdr.Llama2c.Range := [(p - 3, 1), (p - 2, 2)]

theorem header_footprint (m : KernelData) (p : BitVec 64) :
    KeptBytes m (invalidate m p) (headerWrites p) :=
  (KeptBytes.store m _ _).trans (KeptBytes.store _ _ _)

theorem slot_field_region {E H s f} (wf : HeapWF E H) (slot : s ∈ H.slots)
    (field : f ∈ HeapState.slotFieldsOf s) :
    ∃ r ∈ H.regions, r.kind.isRW = true ∧ Within f.range r.range := by
  obtain ⟨r, member, ⟨o, kind⟩, sub⟩ := wf.groupZone f
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s,slot,field⟩)))
  exact ⟨r, member, by rw [kind]; rfl, sub⟩

theorem header_regions {E H s} (wf : HeapWF E H) (slot : s ∈ H.slots) :
    ∀ a ∈ headerWrites s.ptr, ∃ r ∈ H.regions, r.kind.isRW = true ∧ Within a r.range := by
  intro a ha
  simp only [headerWrites, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact slot_field_region (f := ⟨_, 1, s.hdr.setWidth 64⟩) wf slot (by simp [HeapState.slotFieldsOf])
  · exact slot_field_region (f := ⟨_, 2, BitVec.ofNat 64 s.offset⟩) wf slot (by simp [HeapState.slotFieldsOf])

theorem header_invalidated {E H s m} (inv : HeapInv E m H) (slot : s ∈ H.slots)
    (inj : AllInjective m) (exclusive : HeaderExclusive H s.ptr) :
    HeapInv E (invalidate m s.ptr) (dropUser H s.ptr) := by
  obtain ⟨g, member, owner, view⟩ := inv.slotView slot
  have hdr := view.hdr3.1.1
  have low : 3 ≤ s.ptr.toNat ∧ s.ptr.toNat ≤ Memory.userLimit := by
    change (s.ptr - 3).toNat + 1 ≤ 140737488355328 at hdr
    change _ ∧ _ ≤ 140737488355328
    have h2 := view.hdr2.1.1
    change (s.ptr - 2).toNat + 2 ≤ 140737488355328 at h2
    bv_omega
  exact ⟨inv.1.dropUser _, inv.2.1.freeHeader inj low.1 low.2 exclusive,
    (inv.2.2.of_kept (header_footprint m s.ptr)).congr rfl rfl rfl rfl⟩

theorem header_run {E H g s} (v : Regs) (m : KernelData) (inv : HeapInv E m H)
    (slot : s ∈ H.slots) (member : g ∈ H.metas) (geom : SlotGeom g s)
    (inj : AllInjective m) (exclusive : HeaderExclusive H s.ptr) (code : E.code = image.code)
    (addr : word v 3 = g.addr) (idx : word v 1 = BitVec.ofNat 64 s.idx) (ptr : word v 9 = s.ptr) :
    let mid := invalidate m s.ptr
    ∃ w, StepsLe image 25 (blk 14 Fn.__libc_free.b14 v m []) (blk 17 Fn.__libc_free.b17 w mid []) ∧
      HeapInv E mid (dropUser H s.ptr) ∧ MaskFrame w = MaskFrame v ∧
      word w 0 = (g.avail ||| g.freed).setWidth 64 ∧ word w 2 = g.freed.setWidth 64 ∧
      word w 6 = (selfMask s.idx).setWidth 64 ∧ word w 7 = (allMask32 g).setWidth 64 := by
  dsimp only
  have wr (a) (ha : a ∈ headerWrites s.ptr) : Writable image.code m a.1 a.2 := by
    obtain ⟨r, hr, kind, sub⟩ := header_regions inv.1 slot a ha
    rw [← code]
    exact (inv.2.1.rw r hr kind).2.sub sub.1 sub.2
  have facts := MetaFacts.of_fields fun f hf => inv.2.1.fields f (HeapState.mem_fields_meta member hf)
  have bound : s.idx < 32 := by have := geom.hdrIdx; omega
  obtain ⟨u, step, frame, self, all⟩ := b14_header v m g addr idx bound facts
    (ptr ▸ wr (s.ptr - 3, 1) (by simp [headerWrites])) (ptr ▸ wr (s.ptr - 2, 2) (by simp [headerWrites]))
  rw [ptr] at step
  have after := header_invalidated inv slot inj exclusive
  have member' : g ∈ (dropUser H s.ptr).metas := member
  have facts' := MetaFacts.of_fields fun f hf => after.2.1.fields f (HeapState.mem_fields_meta member' hf)
  obtain ⟨w, test, same, mask, freed, six, seven⟩ := b15_masks u _ ((congrArg Prod.fst frame).trans addr) self facts' geom bound
  exact ⟨w, ((StepsLe.blockAt func_free step (n := 16) (by decide)).trans
    (StepsLe.blockAt func_free test (n := 9) (by decide))), after, same.trans frame, mask, freed,
    (congrArg (Value.get 64) six).trans self, (congrArg (Value.get 64) seven).trans all⟩

end ProvableZdr.Mallocng.Free
