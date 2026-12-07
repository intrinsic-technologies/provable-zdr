import ProvableZdr.Mallocng.AllocSlot.AvailableMem
import ProvableZdr.Mallocng.NtfWF

/-! Removing available bits preserves heap well-formedness. In particular, the
selected slot is in transit between `alloc_slot` and `enframe`. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (NumDisjoint)

/-- Subtracting the isolated lowest set bit clears that bit alone. -/
theorem clearLow_eq (x : BitVec 32) (nz : x ≠ 0) :
    x - BitVec.twoPow 32 x.ctz.toNat = x &&& ~~~(BitVec.twoPow 32 x.ctz.toNat) := by
  let bit := BitVec.twoPow 32 x.ctz.toNat
  have hit : x &&& bit = bit := by
    rw [BitVec.and_twoPow, BitVec.getLsbD_true_ctz_of_ne_zero nz]; rfl
  have apart : (x &&& ~~~bit) &&& bit = 0 := by rw [BitVec.and_assoc]; simp
  have sum : (x &&& ~~~bit) + bit = x := by
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ apart]
    calc (x &&& ~~~bit) ||| bit = (x &&& ~~~bit) ||| (x &&& bit) := by rw [hit]
      _ = x := by rw [← BitVec.and_or_distrib_left, BitVec.not_or_self, BitVec.and_allOnes]
  change x - bit = x &&& ~~~bit
  bv_omega

/-- The low available bit names an active, unoccupied slot. -/
theorem available_index {E H} (wf : HeapWF E H) {g : Meta} (hg : g ∈ H.metas) (nz : g.avail ≠ 0) :
    let i := g.avail.ctz.toNat
    i ≤ g.activeIdx ∧ i ≤ g.lastIdx ∧ g.freed.getLsbD i = false ∧
      ∀ s ∈ H.slots, s.owner = g.addr → s.idx ≠ i := by
  dsimp only
  have masks := (wf.metaOk g hg).2.2.2.1
  have hit := BitVec.getLsbD_true_ctz_of_ne_zero nz
  have bound := congrArg (fun a : Nat => a.testBit g.avail.ctz.toNat) masks.availActive
  have active : g.avail.ctz.toNat ≤ g.activeIdx := by
    change g.avail.toNat.testBit g.avail.ctz.toNat = true at hit
    simp only [Meta.activeMask, Nat.testBit_and, Nat.testBit_two_pow_sub_one, hit, Bool.true_and,
      decide_eq_true_eq] at bound
    omega
  have free := congrArg (fun b : BitVec 32 => b.getLsbD g.avail.ctz.toNat) masks.disjoint
  refine ⟨active, Nat.le_trans active masks.activeLe, by simpa [hit] using free, ?_⟩
  intro s hs owner eq
  obtain ⟨x, hx, a, geom⟩ := wf.slotOk s hs
  have same := wf.layout.meta_unique hg hx (a.trans owner)
  subst x
  have clear := geom.availClear
  rw [eq, hit] at clear
  contradiction

/-- One of the fields of an updated meta is either unchanged or is the four-byte
available mask, with exactly its former address and width. -/
private theorem avail_fields {g : Meta} {v : BitVec 32} {f : Field}
    (hf : f ∈ HeapState.metaFieldsOf {g with avail := v}) :
    f ∈ HeapState.metaFieldsOf g ∨ (f.width = 4 ∧ ∃ f₀ ∈ HeapState.metaFieldsOf g, f.range = f₀.range) := by
  simp only [HeapState.metaFieldsOf, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (right; refine ⟨rfl, ⟨g.addr + 24, 4, g.avail.setWidth 64⟩, ?_, rfl⟩; simp [HeapState.metaFieldsOf])
    | (left; simp [HeapState.metaFieldsOf])

theorem setAvail_wf {E H} (wf : HeapWF E H) {g : Meta} (hg : g ∈ H.metas) (v : BitVec 32)
    (subset : v &&& g.avail = v) : HeapWF E (H.updMetas (setAvail g.addr v)) := by
  let φ := setAvail g.addr v
  have shape := setAvail_shape g.addr v
  have layout := wf.layout.updMetas shape
  have property (x : Meta) (hx : x ∈ H.metas) :
      (φ x).avail &&& x.avail = (φ x).avail := by
    by_cases ha : x.addr = g.addr
    · have eq := wf.layout.meta_unique hg hx ha
      subst x
      simpa [φ, setAvail] using subset
    · simp [φ, setAvail, ha]
  have unchanged (x : Meta) : (φ x).prev = x.prev ∧ (φ x).next = x.next ∧ (φ x).freed = x.freed := by
    unfold φ setAvail
    split <;> exact ⟨rfl, rfl, rfl⟩
  have zero (x : Meta) (hx : x ∈ H.metas) (empty : x.avail = 0) : (φ x).avail = 0 := by
    have h := property x hx; simpa [empty] using h.symm
  have fields {f : Field} (hf : f ∈ (H.updMetas φ).fields) :
      f ∈ H.fields ∨ (f.width = 4 ∧ ∃ f₀ ∈ H.fields, f.range = f₀.range) := by
    have idOn : ∀ x, x.addr ∉ [g.addr] → φ x = x := fun x hx => by
      simp [φ, setAvail, show x.addr ≠ g.addr by simpa using hx]
    rcases HeapState.mem_fields_updMetas shape idOn (wf.layout.meta_not_free hg) hf with h | h | ⟨x, hx, ha, h⟩
    · exact Or.inl (HeapState.fieldsWithout_sub h)
    · exact Or.inl (HeapState.ctx_mem_fields h)
    · have same : x.addr = g.addr := List.mem_singleton.mp ha
      have hxφ : setAvail g.addr v x = {x with avail := v} := by simp [setAvail, same]
      rw [hxφ] at h
      rcases avail_fields h with old | ⟨w, f₀, old, range⟩
      · exact Or.inl (HeapState.mem_fields_meta hx old)
      · exact Or.inr ⟨w, f₀, HeapState.mem_fields_meta hx old, range⟩
  refine ⟨wf.init, fun h0 => absurd ((wf.empty h0).2.1 ▸ hg) List.not_mem_nil, layout.areaAligned,
    layout.areaRegion, wf.areasNodup, layout.issued, layout.metasNodup, wf.availCount, wf.availMeta,
    ?_, wf.boundsMap φ (fun x => (shape x).word),
    wf.reuseMap φ (fun x hx safe => safe.of_subset (shape x).word (property x hx) (unchanged x).2.2), fun _ hx => groupOk_upd shape wf hx, ?_, wf.slotKeys, ringClass_upd shape wf, ?_,
    wf.freeLinked, wf.ringsNodup, ?_, ringPartial_upd shape wf, ?_, wf.reserve, wf.reserveAligned,
    wf.brkOk, layout.regionsDisjoint, layout.regionsLow, layout.regionsForeign, wf.regionsCode,
    layout.regionsCtx, ?_, wf.allocsGroup, layout.groupZone, ?_, layout.staticApart, wf.regionsPos, wf.regionsAboveZero, wf.regionsBelowTaskSize⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨last, cls, free, masks, large⟩ := wf.metaOk x hx
    by_cases ha : x.addr = g.addr
    · have eq := wf.layout.meta_unique hg hx ha
      subst x
      simp only [setAvail, ↓reduceIte]
      have subNat := congrArg BitVec.toNat subset
      simp only [BitVec.toNat_and] at subNat
      have fits (bound : Nat) (h : g.avail.toNat &&& bound = g.avail.toNat) : v.toNat &&& bound = v.toNat := by
        calc v.toNat &&& bound = (v.toNat &&& g.avail.toNat) &&& bound := by rw [subNat]
          _ = v.toNat := by rw [Nat.and_assoc, h, subNat]
      refine ⟨last, cls, free, ⟨?_, fits _ masks.availIn, masks.freedIn, fits _ masks.availActive,
        masks.inactiveFreed, masks.activeLe, masks.classZeroFull⟩, large⟩
      change v &&& g.freed = 0
      calc v &&& g.freed = (v &&& g.avail) &&& g.freed := by rw [subset]
        _ = 0 := by rw [BitVec.and_assoc, masks.disjoint]; simp
    · simpa [setAvail, ha] using wf.metaOk x hx
  · intro s hs
    obtain ⟨x, hx, owner, geom⟩ := wf.slotOk s hs
    have subBit := congrArg (fun b : BitVec 32 => b.getLsbD s.idx) (property x hx)
    simp only [BitVec.getLsbD_and, geom.availClear, Bool.and_false] at subBit
    exact ⟨φ x, List.mem_map_of_mem hx, (shape x).addr.trans owner,
      geom.congr (shape x) subBit.symm (by rw [(unchanged x).2.2]; exact geom.freedClear)⟩
  · intro sc i hi
    obtain ⟨x, hx, a, p, n⟩ := wf.ringLinked sc i hi
    exact ⟨φ x, List.mem_map_of_mem hx, (shape x).addr.trans a, (unchanged x).1.trans p, (unchanged x).2.1.trans n⟩
  · intro sc a ha y hy eq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have h := wf.ringTail sc a ha x hx ((shape x).addr.symm.trans eq)
    exact ⟨zero x hx h.1, (unchanged x).2.2 ▸ h.2⟩
  · intro y hy off
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have h := wf.offRing x hx (by rwa [← (shape x).addr])
    exact ⟨zero x hx h.1, (unchanged x).2.2.trans h.2.1, (unchanged x).1.trans h.2.2.1,
      (unchanged x).2.1.trans h.2.2.2⟩
  · intro a ha f hf
    rcases fields hf with old | ⟨_, f₀, old, range⟩
    · exact wf.allocsApart a ha f old
    · rw [range]; exact wf.allocsApart a ha f₀ old
  · intro y hy f hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    rw [(shape x).group, (shape x).addr]
    rcases fields hf with old | ⟨width, f₀, old, range⟩
    · exact wf.headerExcl x hx f old
    · rcases wf.headerExcl x hx f₀ old with rfl | off
      · have sizes := congrArg Prod.snd range
        change f.width = 8 at sizes; omega
      · exact Or.inr (range ▸ off)

end ProvableZdr.Mallocng.AllocSlot
