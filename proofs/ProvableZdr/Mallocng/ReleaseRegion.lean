import ProvableZdr.Mallocng.GroupGeometry

/-! Removing the mapping returned by nontrivial_free. Its pages remain charged. -/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint)

def HeapState.unmapGroup (H : HeapState) (r : Region) : HeapState :=
  { H with regions := H.regions.erase r, spent := H.spent + r.dataPages }

theorem HeapState.dataPages_unmapGroup {H : HeapState} {r : Region} (hr : r ∈ H.regions) :
    (H.unmapGroup r).dataPages = H.dataPages := by
  have sumPerm {xs ys : List Nat} (p : xs.Perm ys) : xs.sum = ys.sum := by
    induction p with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp [Nat.add_left_comm]
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have perm := sumPerm ((List.perm_cons_erase hr).map Region.dataPages)
  simp only [List.map_cons, List.sum_cons] at perm
  unfold unmapGroup dataPages; dsimp only; omega

/-- A released mapping whose owner is gone contains no surviving group's storage. -/
theorem HeapWF.unmapGroup {E H} (wf : HeapWF E H) {r : Region} {a : BitVec 64}
    (kind : r.kind = .group a) (gone : a ∉ H.metaAddrs) : HeapWF E (H.unmapGroup r) := by
  have keep {q : Region} (hq : q ∈ H.regions) (ne : q.kind ≠ r.kind) :
      q ∈ (H.unmapGroup r).regions :=
    (List.mem_erase_of_ne (fun eq => ne (congrArg Region.kind eq))).mpr hq
  have mapped {x : Meta} (hx : x ∈ H.metas) {prov : Prov}
      (reg : (⟨x.group, x.maplen * 4096, prov, .group x.addr⟩ : Region) ∈ H.regions) :=
    keep reg (by rw [kind]; intro e; cases e; exact gone (List.mem_map_of_mem hx))
  have root {w : Range} {g : Meta} (hg : g ∈ H.metas) (inGroup : Within w g.extent) :
      ∃ q ∈ (H.unmapGroup r).regions, (∃ owner, q.kind = .group owner) ∧ Within w q.range := by
    obtain ⟨x, hx, prov, reg, covers⟩ := wf.groupRoot g hg
    exact ⟨_, mapped hx reg, ⟨_, rfl⟩, Within.trans inGroup covers⟩
  refine { wf with
    areaRegion := fun A hA => ?_
    groupOk := fun g hg => ?_
    reserve := fun positive => keep (wf.reserve positive) (by rw [kind]; simp)
    regionsDisjoint := wf.regionsDisjoint.sublist List.erase_sublist
    regionsLow := fun q hq => wf.regionsLow q (List.mem_of_mem_erase hq)
    regionsForeign := fun q hq => wf.regionsForeign q (List.mem_of_mem_erase hq)
    regionsCode := fun q hq => wf.regionsCode q (List.mem_of_mem_erase hq)
    regionsCtx := fun q hq => wf.regionsCtx q (List.mem_of_mem_erase hq)
    allocsGroup := fun al hal => ?_
    groupZone := fun f hf => ?_
    staticApart := fun q hq => wf.staticApart q (List.mem_of_mem_erase hq)
    regionsPos := fun q hq => wf.regionsPos q (List.mem_of_mem_erase hq)
    regionsAboveZero := fun q hq => wf.regionsAboveZero q (List.mem_of_mem_erase hq)
    regionsBelowTaskSize := fun q hq => wf.regionsBelowTaskSize q (List.mem_of_mem_erase hq) }
  · obtain ⟨prov, reg⟩ := wf.areaRegion A hA
    exact ⟨prov, keep reg (by rw [kind]; simp)⟩
  · obtain ⟨aligned, region, nested⟩ := wf.groupOk g hg
    refine ⟨aligned, fun nz => ?_, nested⟩
    obtain ⟨⟨prov, hr⟩, fits⟩ := region nz
    exact ⟨⟨prov, mapped hg hr⟩, fits⟩
  · obtain ⟨s, hs, eq⟩ := List.mem_filterMap.mp hal
    obtain ⟨g, hg, _, geom⟩ := wf.slotOk s hs
    cases occ : s.occ with
    | group => simp [occ] at eq
    | user n =>
      simp [occ] at eq
      subst al
      exact root hg (geom.userWithin wf hg occ)
  · obtain ⟨g, hg, incl⟩ := wf.fieldExtent hf
    exact root hg incl

/-- A nonempty mapinfo identifies an entry meta whose owner address has left the live metas.
Nested releases pass the ancestor's mapinfo through every return. -/
theorem NtfRel.releasedMeta {H H' g idx mi} (rel : NtfRel H g idx H' mi) (nz : mi.2 ≠ 0) :
    ∃ x ∈ H.metas, x.maplen ≠ 0 ∧ mi.1 = x.group ∧ mi.2 = BitVec.ofNat 64 (x.maplen * 4096) ∧
      x.addr ∉ H'.metaAddrs := by
  induction rel with
  | orOnly | requeue => exact (nz rfl).elim
  | @releaseMapped H g idx hg _ mapped =>
    refine ⟨g, hg, mapped, rfl, rfl, ?_⟩
    intro present
    obtain ⟨x, hx, e⟩ := List.mem_map.mp present
    rw [(freeQueue_parts _ _).2.2.2.1] at hx
    have ne := (List.mem_filter.mp hx).2
    simp [e] at ne
  | @releaseNested H g idx mid mi _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨x, hx, mapped, ptr, len, gone⟩ := ih nz
    have keeps := (NtfKeeps.unring H g).trans (NtfKeeps.dropMeta (unring H g) g)
    obtain ⟨old, ho, shape⟩ := keeps.metas x hx
    refine ⟨old, ho, ?_, ptr.trans shape.group, ?_, ?_⟩
    · simpa [Meta.maplen, shape.word] using mapped
    · simpa [Meta.maplen, shape.word] using len
    · rw [← shape.addr]
      simpa only [HeapState.metaAddrs, (freeQueue_parts mid g.addr).2.2.2.1] using gone

/-- The public free continuation can erase exactly the returned region after a successful
munmap, preserving well-formedness and the page charge. -/
theorem NtfRel.unmapGroup {E H H' g idx mi} (rel : NtfRel H g idx H' mi)
    (entry : HeapWF E H) (post : HeapWF E H') (nz : mi.2 ≠ 0) :
    ∃ r ∈ H'.regions, r.base = mi.1 ∧ r.len = mi.2.toNat ∧ (∃ a, r.kind = .group a) ∧
      HeapWF E (H'.unmapGroup r) ∧ (H'.unmapGroup r).dataPages = H'.dataPages := by
  obtain ⟨x, hx, mapped, ptr, len, gone⟩ := rel.releasedMeta nz
  obtain ⟨⟨prov, hr⟩, _⟩ := (entry.groupOk x hx).2.1 mapped
  let r : Region := ⟨x.group, x.maplen * 4096, prov, .group x.addr⟩
  have hr' : r ∈ H'.regions := rel.keeps.regions ▸ hr
  have hi := entry.regionsLow _ hr
  change x.group.toNat + x.maplen * 4096 ≤ Memory.userLimit at hi
  refine ⟨r, hr', ptr.symm, ?_, ⟨_, rfl⟩, post.unmapGroup (r := r) rfl gone,
    HeapState.dataPages_unmapGroup hr'⟩
  rw [len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Memory.userLimit at hi; omega)]

end ProvableZdr.Mallocng
