import ProvableZdr.Mallocng.MemRelease
import ProvableZdr.Mallocng.Rings

/-!
# Well-formedness through `nontrivial_free`'s release

`HeapWF` for the heap the recursive call of a nested `free_group` starts from,
`dropMeta (unring H g) g`, and for the heaps `NtfRel` produces.
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint AllInjective KeptBytes)

/-! ## `activate_group`'s masks -/

theorem actMask_key : ∀ k, k < 32 → ((2 : BitVec 32) <<< k - 1).toNat = 2 ^ (k + 1) - 1 := by
  decide

theorem actMask_toNat (x : Meta) : (actMask x).toNat = x.activeMask := by
  unfold actMask Meta.activeMask
  exact actMask_key _ (Nat.mod_lt _ (by decide))

theorem actMask_getLsbD (x : Meta) (i : Nat) : (actMask x).getLsbD i = decide (i ≤ x.activeIdx) := by
  rw [BitVec.getLsbD, actMask_toNat]
  unfold Meta.activeMask
  rw [Nat.testBit_two_pow_sub_one]
  simp only [decide_eq_decide]; omega

theorem activateMeta_self (h : Meta) :
    activateMeta h.addr h =
      { h with avail := h.freed &&& actMask h, freed := h.freed &&& ~~~(actMask h) } := by
  unfold activateMeta; simp

theorem land_sub {a b m : Nat} (h : a &&& m = a) : (a &&& b) &&& m = a &&& b := by
  rw [Nat.and_assoc, Nat.and_comm b m, ← Nat.and_assoc, h]

/-- **`activate_group` keeps the masks well formed**: the activated freed slots become
available, the rest stay freed. -/
theorem MasksOk.activate {h : Meta} (hm : h.MasksOk) : (activateMeta h.addr h).MasksOk := by
  rw [activateMeta_self]
  refine ⟨?_, ?_, ?_, ?_, ?_, hm.activeLe, hm.classZeroFull⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
    cases h.freed.getLsbD i <;> cases (actMask h).getLsbD i <;> simp [hi]
  · show (h.freed &&& actMask h).toNat &&& h.allMask = (h.freed &&& actMask h).toNat
    rw [BitVec.toNat_and]; exact land_sub hm.freedIn
  · show (h.freed &&& ~~~(actMask h)).toNat &&& h.allMask = (h.freed &&& ~~~(actMask h)).toNat
    rw [BitVec.toNat_and]; exact land_sub hm.freedIn
  · show (h.freed &&& actMask h).toNat &&& h.activeMask = (h.freed &&& actMask h).toNat
    rw [BitVec.toNat_and, ← actMask_toNat, Nat.and_assoc, Nat.and_self]
  · intro i hi hl
    show (h.freed &&& ~~~(actMask h)).getLsbD i = true
    have hl32 : i < 32 := by
      have := hm.activeLe; unfold Meta.lastIdx at hl; omega
    have hn : ¬ (i ≤ h.activeIdx) := by
      have : h.activeIdx < i := hi
      omega
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, actMask_getLsbD, hm.inactiveFreed i hi hl,
      hl32, hn, decide_true, decide_false, Bool.not_false, Bool.and_true, Bool.true_and]

/-! ## What `unring` does to each meta and ring -/

variable {E : HeapEnv} {H : HeapState}

theorem HeapWF.ring_sc (hwf : HeapWF E H) {g : Meta} (hg : g ∈ H.metas) {sc : Nat}
    (h : g.addr ∈ H.rings sc) : sc = g.sc := by
  obtain ⟨-, x, hx, hxa, hxs⟩ := hwf.ringClass sc g.addr h
  have := hwf.layout.meta_unique hg hx hxa
  subst this; exact hxs.symm

theorem dequeueMeta_other {g x : Meta} (hpx : x.addr ≠ g.prev) (hnx : x.addr ≠ g.next)
    (hgx : x.addr ≠ g.addr) : dequeueMeta g x = x := by
  unfold dequeueMeta; simp [hpx, hnx, hgx]

/-- **`unring` in one statement**: one shape-preserving map on the metas, `g` erased from its
class's ring, the links `dequeue` sets, and masks unchanged except on the head `activate_group`
activates. -/
theorem unring_facts (hwf : HeapWF E H) {g : Meta} (hg : g ∈ H.metas) :
    ∃ Φ : Meta → Meta, (∀ x, SameShape x (Φ x)) ∧ (unring H g).metas = H.metas.map Φ ∧
      (∀ sc, (unring H g).rings sc =
        if sc = g.sc then (H.rings g.sc).erase g.addr else H.rings sc) ∧
      (∀ x ∈ H.metas, x.addr ≠ g.addr →
        (Φ x).prev = (dequeueMeta g x).prev ∧ (Φ x).next = (dequeueMeta g x).next) ∧
      (∀ x ∈ H.metas, x.addr ≠ g.addr →
        ((Φ x).avail = x.avail ∧ (Φ x).freed = x.freed) ∨
        (x.addr = ((H.rings g.sc).erase g.addr).headD 0 ∧ H.active g.sc = g.addr ∧
          (Φ x).avail = x.freed &&& actMask x ∧ (Φ x).freed = x.freed &&& ~~~(actMask x))) := by
  have hl := hwf.layout
  unfold unring
  split
  · next hring =>
    split
    · next hact =>
      refine ⟨activateMeta ((dequeueState H g).active g.sc) ∘ dequeueMeta g,
        fun x => (dequeueMeta_shape g x).trans (activateMeta_shape _ _), ?_, ?_, ?_, ?_⟩
      · unfold dequeueState HeapState.updMetas; simp [List.map_map]; rfl
      · intro sc; simp [dequeueState, HeapState.updMetas, HeapState.setRing]
      · intro x _ _
        simp only [Function.comp]; unfold activateMeta; split <;> exact ⟨rfl, rfl⟩
      · intro x _ hxg
        simp only [Function.comp]
        have hd : (dequeueMeta g x).avail = x.avail ∧ (dequeueMeta g x).freed = x.freed ∧
            (dequeueMeta g x).addr = x.addr ∧ actMask (dequeueMeta g x) = actMask x := by
          unfold dequeueMeta actMask Meta.activeIdx; dsimp only
          split
          · exact ⟨rfl, rfl, rfl, rfl⟩
          · split <;> split <;> exact ⟨rfl, rfl, rfl, rfl⟩
        unfold activateMeta
        split
        · next hxa =>
          right
          refine ⟨?_, hact.1, ?_, ?_⟩
          · rw [← hd.2.2.1, hxa]; simp [dequeueState, HeapState.updMetas, HeapState.setRing,
              HeapState.active]
          · simp only; rw [hd.2.1, hd.2.2.2]
          · simp only; rw [hd.2.1, hd.2.2.2]
        · left; exact ⟨hd.1, hd.2.1⟩
    · refine ⟨dequeueMeta g, dequeueMeta_shape g, rfl,
        fun sc => by simp [dequeueState, HeapState.updMetas, HeapState.setRing],
        fun x _ _ => ⟨rfl, rfl⟩, fun x _ _ => Or.inl ?_⟩
      unfold dequeueMeta; dsimp only
      split
      · exact ⟨rfl, rfl⟩
      · split <;> split <;> exact ⟨rfl, rfl⟩
  · next hring =>
    refine ⟨id, fun x => SameShape.refl x, by simp, fun sc => ?_, fun x hx hxg => ?_,
      fun x _ _ => Or.inl ⟨rfl, rfl⟩⟩
    · split
      · next h => subst h; exact (List.erase_of_not_mem hring).symm
      · rfl
    · -- off its ring, `g`'s links are 0 and no meta is at 0
      have hoff : g.addr ∉ H.ringed := by
        intro hr
        obtain ⟨sc, hsc, hin⟩ := List.mem_flatMap.1 hr
        rw [hwf.ring_sc hg hin] at hin
        exact hring hin
      obtain ⟨-, -, hp0, hn0⟩ := hwf.offRing g hg hoff
      have hx0 : x.addr ≠ 0 :=
        hl.meta_ne_zero (List.mem_append_left _ (List.mem_map_of_mem hx))
      rw [dequeueMeta_other (by rw [hp0]; exact hx0) (by rw [hn0]; exact hx0) hxg]
      exact ⟨rfl, rfl⟩

/-! ## Transfer lemmas -/

theorem SameShape.symm {x y : Meta} (h : SameShape x y) : SameShape y x :=
  ⟨h.addr.symm, h.group.symm, h.word.symm, h.activeByte.symm⟩

theorem SameShape.activeIdx {x y : Meta} (h : SameShape x y) : y.activeIdx = x.activeIdx := by
  unfold Meta.activeIdx; rw [h.activeByte]

theorem SameShape.maplen {x y : Meta} (h : SameShape x y) : y.maplen = x.maplen := by
  unfold Meta.maplen; rw [h.word]

theorem SameShape.freeable {x y : Meta} (h : SameShape x y) : y.freeable = x.freeable := by
  unfold Meta.freeable; rw [h.word]

theorem SameShape.storage {x y : Meta} (h : SameShape x y) : y.storage = x.storage := by
  unfold Meta.storage; rw [h.group]

theorem SameShape.act {x y : Meta} (h : SameShape x y) : actMask y = actMask x := by
  unfold ProvableZdr.Mallocng.actMask; rw [h.activeIdx]

theorem MasksOk.congr {x y : Meta} (hs : SameShape x y) (ha : y.avail = x.avail)
    (hf : y.freed = x.freed) (hm : x.MasksOk) : y.MasksOk := by
  have hl := hs.lastIdx
  have hai := hs.activeIdx
  have ham : y.allMask = x.allMask := by unfold Meta.allMask; rw [hl]
  have hac : y.activeMask = x.activeMask := by unfold Meta.activeMask; rw [hai]
  exact ⟨by rw [ha, hf]; exact hm.disjoint, by rw [ha, ham]; exact hm.availIn,
    by rw [hf, ham]; exact hm.freedIn, by rw [ha, hac]; exact hm.availActive,
    fun i h1 h2 => by rw [hf]; exact hm.inactiveFreed i (hai ▸ h1) (hl ▸ h2),
    by rw [hai, hl]; exact hm.activeLe, by rw [hs.sc, hai, hl]; exact hm.classZeroFull⟩

theorem MasksOk.of_act {x y : Meta} (hs : SameShape x y) (ha : y.avail = x.freed &&& actMask x)
    (hf : y.freed = x.freed &&& ~~~(actMask x)) (hm : x.MasksOk) : y.MasksOk := by
  have h1 := MasksOk.activate hm
  have hz : SameShape (activateMeta x.addr x) y := (activateMeta_shape x.addr x).symm.trans hs
  refine MasksOk.congr hz ?_ ?_ h1 <;> rw [activateMeta_self]
  · exact ha
  · exact hf

theorem SlotGeom.congr {x y : Meta} {s : Slot} (hs : SameShape x y)
    (ha : y.avail.getLsbD s.idx = false) (hf : y.freed.getLsbD s.idx = false)
    (hg : SlotGeom x s) : SlotGeom y s := by
  have hst := hs.stride
  have hre : ∀ n, HeapState.reservedOf y s n = HeapState.reservedOf x s n := fun n => by
    unfold HeapState.reservedOf HeapState.slotEnd; rw [hs.slotStart, hst]
  exact ⟨by rw [hs.lastIdx]; exact hg.idxLe, ha, hf, hg.hdrIdx, by rw [hs.storage]; exact hg.ptrEq,
    hg.offsetLt, by rw [hst]; exact hg.inSlot, by rw [hs.sc]; exact hg.classRange,
    by rw [hs.maplen]; exact hg.inMap, fun n hn => by rw [hst, hre]; exact hg.user n hn,
    fun n hn => by rw [hre]; exact hg.reservedLt32 n hn, hg.nested⟩

theorem flatMap_sublist {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, (f a).Sublist (g a)) : (l.flatMap f).Sublist (l.flatMap g) := by
  induction l with
  | nil => exact List.Sublist.slnil
  | cons a l ih =>
    simp only [List.flatMap_cons]
    exact List.Sublist.append (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem erase_tail_sub {L : List (BitVec 64)} {a x : BitVec 64} (h : x ∈ (L.erase a).tail) :
    x ∈ L.tail := by
  cases L with
  | nil => simp at h
  | cons b rest =>
    by_cases hb : b = a
    · subst hb; simp only [List.erase_cons_head, List.tail_cons] at h ⊢
      exact List.mem_of_mem_tail h
    · rw [List.erase_cons_tail (by simpa using hb)] at h
      simp only [List.tail_cons] at h ⊢
      exact List.erase_subset h

/-- The context fields' ranges do not depend on the heap. -/
theorem HeapState.ctxFields_ranges (X Y : HeapState) :
    X.ctxFields.map Field.range = Y.ctxFields.map Field.range := by
  unfold HeapState.ctxFields
  simp [List.map_append, List.map_map, Function.comp, HeapState.ctxField, Field.range]

/-- `g`'s neighbours: members of its ring, or 0 when it is on no ring. -/
theorem HeapWF.neighbours (hwf : HeapWF E H) {g : Meta} (hg : g ∈ H.metas) :
    (g.addr ∈ H.rings g.sc → g.prev ∈ H.rings g.sc ∧ g.next ∈ H.rings g.sc) ∧
    (g.addr ∉ H.rings g.sc → g.prev = 0 ∧ g.next = 0) := by
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · obtain ⟨k, hk, hkg⟩ := List.getElem_of_mem hr
    obtain ⟨x, hx, hxa, hxp, hxn⟩ := hwf.ringLinked g.sc k hk
    have := hwf.layout.meta_unique hg hx (hxa.trans hkg)
    subst this
    rw [hxp, hxn]
    have hn : 0 < (H.rings x.sc).length := by omega
    exact ⟨by rw [getD_of_lt (Nat.mod_lt _ hn)]; exact List.getElem_mem _,
      by rw [getD_of_lt (Nat.mod_lt _ hn)]; exact List.getElem_mem _⟩
  · have hoff : g.addr ∉ H.ringed := by
      intro h
      obtain ⟨sc, -, hin⟩ := List.mem_flatMap.1 h
      rw [hwf.ring_sc hg hin] at hin
      exact hr hin
    obtain ⟨-, -, hp, hn⟩ := hwf.offRing g hg hoff
    exact ⟨hp, hn⟩

/-! ## The metas after the release -/

/-- `x` is the meta `x0` of `H` after `unring H g`: same shape, `dequeue`'s links, masks unchanged
or (for the new head of `g`'s ring, when `g` headed it) activated. -/
structure RelMeta (H : HeapState) (g x0 x : Meta) : Prop where
  mem : x0 ∈ H.metas
  ne : x0.addr ≠ g.addr
  shape : SameShape x0 x
  prev : x.prev = (dequeueMeta g x0).prev
  next : x.next = (dequeueMeta g x0).next
  masks : (x.avail = x0.avail ∧ x.freed = x0.freed) ∨
    (x0.addr = ((H.rings g.sc).erase g.addr).headD 0 ∧ H.active g.sc = g.addr ∧
      x.avail = x0.freed &&& actMask x0 ∧ x.freed = x0.freed &&& ~~~(actMask x0))

theorem unring_parts (H : HeapState) (g : Meta) :
    (unring H g).ctx = H.ctx ∧ (unring H g).areas = H.areas ∧ (unring H g).frees = H.frees ∧
      (unring H g).regions = H.regions ∧ (unring H g).slots = H.slots := by
  unfold unring
  split
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem flatMap_sublist_of_mem {α β : Type} {l : List α} {f : α → List β} {a : α} (h : a ∈ l) :
    (f a).Sublist (l.flatMap f) := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    simp only [List.flatMap_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.sublist_append_left _ _
    · exact (ih h).trans (List.sublist_append_right _ _)

theorem HeapWF.rings_nodup (hwf : HeapWF E H) {sc : Nat} (hsc : sc < 48) : (H.rings sc).Nodup :=
  (flatMap_sublist_of_mem (f := H.rings) (List.mem_range.2 hsc)).nodup hwf.ringsNodup

theorem rel_of_mem (hwf : HeapWF E H) {g : Meta} (hg : g ∈ H.metas) {x : Meta}
    (hx : x ∈ (dropMeta (unring H g) g).metas) : ∃ x0, RelMeta H g x0 x := by
  obtain ⟨Φ, hΦ, hmet, -, hlnk, hmsk⟩ := unring_facts hwf hg
  have hx' := List.mem_filter.1 hx
  rw [hmet] at hx'
  have hne := hx'.2
  obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx'.1
  have hne0 : x0.addr ≠ g.addr := by
    have := hne; rw [(hΦ x0).addr] at this; simpa using this
  exact ⟨x0, hx0, hne0, hΦ x0, (hlnk x0 hx0 hne0).1, (hlnk x0 hx0 hne0).2, hmsk x0 hx0 hne0⟩

theorem mem_of_rel (hwf : HeapWF E H) {g : Meta} (hg : g ∈ H.metas) {x0 : Meta}
    (hx0 : x0 ∈ H.metas) (hne : x0.addr ≠ g.addr) :
    ∃ x, x ∈ (dropMeta (unring H g) g).metas ∧ RelMeta H g x0 x := by
  obtain ⟨Φ, hΦ, hmet, -, hlnk, hmsk⟩ := unring_facts hwf hg
  refine ⟨Φ x0, ?_, hx0, hne, hΦ x0, (hlnk x0 hx0 hne).1, (hlnk x0 hx0 hne).2, hmsk x0 hx0 hne⟩
  unfold dropMeta
  refine List.mem_filter.2 ⟨by rw [hmet]; exact List.mem_map_of_mem hx0, ?_⟩
  rw [(hΦ x0).addr]; simpa using hne

theorem rings_release (hwf : HeapWF E H) {g : Meta} (hg : g ∈ H.metas) (sc : Nat) :
    (dropMeta (unring H g) g).rings sc =
      if sc = g.sc then (H.rings g.sc).erase g.addr else H.rings sc := by
  obtain ⟨Φ, -, -, hrng, -, -⟩ := unring_facts hwf hg
  exact hrng sc

/-- A ring member after the release was a member before, and is not `g`. -/
theorem mem_rings_release (hwf : HeapWF E H) {g : Meta} (hg : g ∈ H.metas) {sc : Nat}
    {a : BitVec 64} (ha : a ∈ (dropMeta (unring H g) g).rings sc) :
    a ∈ H.rings sc ∧ a ≠ g.addr := by
  rw [rings_release hwf hg] at ha
  split at ha
  · next h =>
    rw [h]
    have hmem : a ∈ H.rings g.sc := List.erase_subset ha
    have hnd := hwf.rings_nodup (hwf.ringClass g.sc a hmem).1
    exact ⟨hmem, fun he => by rw [he] at ha; exact (hnd.mem_erase_iff.1 ha).1 rfl⟩
  · next h =>
    refine ⟨ha, fun he => ?_⟩
    subst he
    exact h (hwf.ring_sc hg ha)

/-! ## The clauses, one by one -/

theorem HeapWF.ring_unique (hwf : HeapWF E H) {sc₁ sc₂ : Nat} {a : BitVec 64}
    (h₁ : a ∈ H.rings sc₁) (h₂ : a ∈ H.rings sc₂) : sc₁ = sc₂ := by
  obtain ⟨-, x, hx, hxa, hxs⟩ := hwf.ringClass sc₁ a h₁
  obtain ⟨-, y, hy, hya, hys⟩ := hwf.ringClass sc₂ a h₂
  have := hwf.layout.meta_unique hx hy (hya.trans hxa.symm)
  subst this; rw [← hxs, ← hys]

theorem rings_release_self (hwf : HeapWF E H) {g : Meta} (hg : g ∈ H.metas) :
    (dropMeta (unring H g) g).rings g.sc = (H.rings g.sc).erase g.addr := by
  rw [rings_release hwf hg]; simp

section Clauses

variable (hwf : HeapWF E H) {g : Meta} (hg : g ∈ H.metas)
include hwf hg

theorem metaOk_release {x : Meta} (hx : x ∈ (dropMeta (unring H g) g).metas) :
    x.lastIdx < 32 ∧ (x.sc < 48 ∨ x.sc = 63) ∧ x.freeable = true ∧ x.MasksOk ∧
      (x.sc = 63 → x.lastIdx = 0 ∧ x.maplen ≠ 0) := by
  obtain ⟨x0, hr⟩ := rel_of_mem hwf hg hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwf.metaOk x0 hr.mem
  have hs := hr.shape
  refine ⟨by rw [hs.lastIdx]; exact h1, by rw [hs.sc]; exact h2, by rw [hs.freeable]; exact h3, ?_,
    by rw [hs.sc, hs.lastIdx, hs.maplen]; exact h5⟩
  rcases hr.masks with ⟨ha, hf⟩ | ⟨-, -, ha, hf⟩
  · exact MasksOk.congr hs ha hf h4
  · exact MasksOk.of_act hs ha hf h4

theorem slots_release_sub {s : Slot} (hs : s ∈ (dropMeta (unring H g) g).slots) : s ∈ H.slots := by
  unfold dropMeta at hs; rw [(unring_parts H g).2.2.2.2] at hs; exact (List.mem_filter.1 hs).1

theorem slotOk_release (hns : ∀ s ∈ H.slots, s.owner ≠ g.addr) {s : Slot}
    (hs : s ∈ (dropMeta (unring H g) g).slots) :
    ∃ x ∈ (dropMeta (unring H g) g).metas, x.addr = s.owner ∧ SlotGeom x s := by
  have hsH := slots_release_sub hwf hg hs
  obtain ⟨x0, hx0, hxa, hgeo⟩ := hwf.slotOk s hsH
  have hne : x0.addr ≠ g.addr := by rw [hxa]; exact hns s hsH
  obtain ⟨x, hx, hr⟩ := mem_of_rel hwf hg hx0 hne
  refine ⟨x, hx, by rw [hr.shape.addr]; exact hxa, SlotGeom.congr hr.shape ?_ ?_ hgeo⟩
  · rcases hr.masks with ⟨ha, -⟩ | ⟨-, -, ha, -⟩
    · rw [ha]; exact hgeo.availClear
    · rw [ha, BitVec.getLsbD_and, hgeo.freedClear, Bool.false_and]
  · rcases hr.masks with ⟨-, hf⟩ | ⟨-, -, -, hf⟩
    · rw [hf]; exact hgeo.freedClear
    · rw [hf, BitVec.getLsbD_and, hgeo.freedClear, Bool.false_and]

theorem groupOk_release (hns : ∀ s ∈ H.slots, s.owner ≠ g.addr) {x : Meta}
    (hx : x ∈ (dropMeta (unring H g) g).metas) :
    x.group.toNat % 16 = 0 ∧
    (x.maplen ≠ 0 → (∃ prov, ⟨x.group, x.maplen * 4096, prov, .group x.addr⟩ ∈
        (dropMeta (unring H g) g).regions) ∧
      x.group.toNat % 4096 = 0 ∧ 16 + x.stride * (x.lastIdx + 1) ≤ x.maplen * 4096) ∧
    (x.maplen = 0 → ∃ s ∈ (dropMeta (unring H g) g).slots, s.occ = .group x.addr ∧ s.ptr = x.group ∧
      ∃ p ∈ (dropMeta (unring H g) g).metas, p.addr = s.owner ∧ x.sc < p.sc ∧
        16 * s.offset + 16 + x.stride * (x.lastIdx + 1) ≤ p.stride * (s.idx + 1)) := by
  obtain ⟨x0, hr⟩ := rel_of_mem hwf hg hx
  have hs := hr.shape
  obtain ⟨hal, hmap, hnest⟩ := hwf.groupOk x0 hr.mem
  have hreg : (dropMeta (unring H g) g).regions = H.regions := (unring_parts H g).2.2.2.1
  refine ⟨by rw [hs.group]; exact hal, fun hm => ?_, fun hm => ?_⟩
  · rw [hs.maplen] at hm
    obtain ⟨⟨prov, hpr⟩, h2, h3⟩ := hmap hm
    refine ⟨⟨prov, by rw [hreg, hs.group, hs.maplen, hs.addr]; exact hpr⟩, by rw [hs.group]; exact h2,
      by rw [hs.stride, hs.lastIdx, hs.maplen]; exact h3⟩
  · rw [hs.maplen] at hm
    obtain ⟨sl, hsl, hocc, hptr, p, hp, hpo, hsc, hfit⟩ := hnest hm
    have hpne : p.addr ≠ g.addr := by rw [hpo]; exact hns sl hsl
    obtain ⟨p', hp', hrp⟩ := mem_of_rel hwf hg hp hpne
    refine ⟨sl, ?_, by rw [hocc, hs.addr], by rw [hptr, hs.group], p', hp',
      by rw [hrp.shape.addr]; exact hpo, by rw [hs.sc, hrp.shape.sc]; exact hsc,
      by rw [hs.stride, hs.lastIdx, hrp.shape.stride]; exact hfit⟩
    unfold dropMeta; rw [(unring_parts H g).2.2.2.2]
    refine List.mem_filter.2 ⟨hsl, ?_⟩
    rw [hocc]; simpa using hr.ne

theorem ringClass_release {sc : Nat} {a : BitVec 64} (ha : a ∈ (dropMeta (unring H g) g).rings sc) :
    sc < 48 ∧ ∃ x ∈ (dropMeta (unring H g) g).metas, x.addr = a ∧ x.sc = sc := by
  obtain ⟨haH, hne⟩ := mem_rings_release hwf hg ha
  obtain ⟨hsc, x0, hx0, hxa, hxs⟩ := hwf.ringClass sc a haH
  obtain ⟨x, hx, hr⟩ := mem_of_rel hwf hg hx0 (by rw [hxa]; exact hne)
  exact ⟨hsc, x, hx, by rw [hr.shape.addr]; exact hxa, by rw [hr.shape.sc]; exact hxs⟩

/-- The new head of `g`'s ring is a member of it. -/
theorem head_mem_release {a : BitVec 64} (ha : a = ((H.rings g.sc).erase g.addr).headD 0)
    (hne : a ≠ 0) : a ∈ (dropMeta (unring H g) g).rings g.sc := by
  rw [rings_release_self hwf hg]
  cases h : (H.rings g.sc).erase g.addr with
  | nil => rw [h] at ha; exact absurd ha hne
  | cons b t => rw [h] at ha; simp only [List.headD_cons] at ha; rw [ha]; exact List.mem_cons_self

theorem ringTail_release {sc : Nat} {a : BitVec 64} (ha : a ∈ ((dropMeta (unring H g) g).rings sc).tail)
    {x : Meta} (hx : x ∈ (dropMeta (unring H g) g).metas) (hxa : x.addr = a) :
    x.avail = 0 ∧ x.freed ≠ 0 := by
  obtain ⟨x0, hr⟩ := rel_of_mem hwf hg hx
  have hx0a : x0.addr = a := by rw [← hr.shape.addr]; exact hxa
  have haT : a ∈ (H.rings sc).tail := by
    rw [rings_release hwf hg] at ha
    split at ha
    · next h => rw [h]; exact erase_tail_sub ha
    · exact ha
  obtain ⟨hav, hfr⟩ := hwf.ringTail sc a haT x0 hr.mem hx0a
  rcases hr.masks with ⟨ha', hf'⟩ | ⟨hhd, -, -, -⟩
  · rw [ha', hf']; exact ⟨hav, hfr⟩
  · exfalso
    -- the activated head is not in a tail
    have haR : a ∈ (dropMeta (unring H g) g).rings sc := List.mem_of_mem_tail ha
    have hne0 : x0.addr ≠ 0 := hwf.layout.meta_ne_zero (List.mem_append_left _ (List.mem_map_of_mem hr.mem))
    have hhR := head_mem_release hwf hg hhd hne0
    rw [hx0a] at hhR
    have hsc := hwf.ring_unique (mem_rings_release hwf hg haR).1 (mem_rings_release hwf hg hhR).1
    subst hsc
    rw [rings_release_self hwf hg] at ha
    rw [hx0a] at hhd
    cases h : (H.rings g.sc).erase g.addr with
    | nil => rw [h] at ha; simp at ha
    | cons b t =>
      rw [h] at ha hhd
      simp only [List.headD_cons, List.tail_cons] at ha hhd
      subst hhd
      have hnd : ((H.rings g.sc).erase g.addr).Nodup :=
        (hwf.rings_nodup (hwf.ringClass g.sc _ (List.erase_subset (by rw [h]; exact List.mem_cons_self))).1).sublist
          List.erase_sublist
      rw [h] at hnd
      exact (List.nodup_cons.1 hnd).1 ha

theorem ringPartial_release (sc : Nat) :
    (((dropMeta (unring H g) g).rings sc).filter fun a =>
      (dropMeta (unring H g) g).metas.any fun x => x.addr == a && decide (x.activeIdx < x.lastIdx)).length
      ≤ 1 := by
  have hsub : ((dropMeta (unring H g) g).rings sc).Sublist (H.rings sc) := by
    rw [rings_release hwf hg]; split
    · next h => rw [h]; exact List.erase_sublist
    · exact List.Sublist.refl _
  have hcongr : ((dropMeta (unring H g) g).rings sc).filter (fun a =>
      (dropMeta (unring H g) g).metas.any fun x => x.addr == a && decide (x.activeIdx < x.lastIdx)) =
      ((dropMeta (unring H g) g).rings sc).filter (fun a =>
      H.metas.any fun x => x.addr == a && decide (x.activeIdx < x.lastIdx)) := by
    apply List.filter_congr
    intro a ha
    have hne := (mem_rings_release hwf hg ha).2
    apply Bool.eq_iff_iff.2
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨x, hx, hxa, hp⟩
      obtain ⟨x0, hr⟩ := rel_of_mem hwf hg hx
      exact ⟨x0, hr.mem, by rw [← hr.shape.addr]; exact hxa,
        by rw [← hr.shape.activeIdx, ← hr.shape.lastIdx]; exact hp⟩
    · rintro ⟨x0, hx0, hxa, hp⟩
      obtain ⟨x, hx, hr⟩ := mem_of_rel hwf hg hx0 (by rw [hxa]; exact hne)
      exact ⟨x, hx, by rw [hr.shape.addr]; exact hxa,
        by rw [hr.shape.activeIdx, hr.shape.lastIdx]; exact hp⟩
  rw [hcongr]
  exact Nat.le_trans (hsub.filter _).length_le (hwf.ringPartial sc)

theorem ringed_release {a : BitVec 64} (ha : a ∈ H.ringed) (hne : a ≠ g.addr) :
    a ∈ (dropMeta (unring H g) g).ringed := by
  obtain ⟨sc, hsc, hin⟩ := List.mem_flatMap.1 ha
  refine List.mem_flatMap.2 ⟨sc, hsc, ?_⟩
  rw [rings_release hwf hg]; split
  · next h => rw [← h]; exact (List.mem_erase_of_ne hne).2 hin
  · exact hin

theorem offRing_release {x : Meta} (hx : x ∈ (dropMeta (unring H g) g).metas)
    (hxr : x.addr ∉ (dropMeta (unring H g) g).ringed) :
    x.avail = 0 ∧ x.freed = 0 ∧ x.prev = 0 ∧ x.next = 0 := by
  obtain ⟨x0, hr⟩ := rel_of_mem hwf hg hx
  have hxa := hr.shape.addr
  have hx0r : x0.addr ∉ H.ringed := fun h => hxr (hxa ▸ ringed_release hwf hg h hr.ne)
  obtain ⟨ha0, hf0, hp0, hn0⟩ := hwf.offRing x0 hr.mem hx0r
  have hne0 : x0.addr ≠ 0 := hwf.layout.meta_ne_zero (List.mem_append_left _ (List.mem_map_of_mem hr.mem))
  -- `g`'s neighbours are ringed after the release, or are `g`, or are 0
  have hnb : ∀ b, (b ∈ H.rings g.sc ∨ b = 0) → x0.addr ≠ b := by
    intro b hb hxb
    rcases hb with hb | hb
    · by_cases hbg : b = g.addr
      · exact hr.ne (hxb.trans hbg)
      · have hm : b ∈ (dropMeta (unring H g) g).rings g.sc := by
          rw [rings_release_self hwf hg]; exact (List.mem_erase_of_ne hbg).2 hb
        have hsc := (hwf.ringClass g.sc b hb).1
        exact hxr (by rw [hxa, hxb]; exact List.mem_flatMap.2 ⟨g.sc, List.mem_range.2 hsc, hm⟩)
    · exact hne0 (hxb.trans hb)
  have hgn := hwf.neighbours hg
  have hpb : g.prev ∈ H.rings g.sc ∨ g.prev = 0 := by
    by_cases hgr : g.addr ∈ H.rings g.sc
    · exact Or.inl (hgn.1 hgr).1
    · exact Or.inr (hgn.2 hgr).1
  have hnb' : g.next ∈ H.rings g.sc ∨ g.next = 0 := by
    by_cases hgr : g.addr ∈ H.rings g.sc
    · exact Or.inl (hgn.1 hgr).2
    · exact Or.inr (hgn.2 hgr).2
  have hdq := dequeueMeta_other (hnb _ hpb) (hnb _ hnb') hr.ne
  have hact : x0.addr = ((H.rings g.sc).erase g.addr).headD 0 → False := by
    intro hhd
    have hm := head_mem_release hwf hg hhd hne0
    have hsc := (hwf.ringClass g.sc x0.addr (mem_rings_release hwf hg hm).1).1
    exact hxr (by rw [hxa]; exact List.mem_flatMap.2 ⟨g.sc, List.mem_range.2 hsc, hm⟩)
  refine ⟨?_, ?_, by rw [hr.prev, hdq, hp0], by rw [hr.next, hdq, hn0]⟩
  · rcases hr.masks with ⟨ha', -⟩ | ⟨hhd, -⟩
    · rw [ha']; exact ha0
    · exact (hact hhd).elim
  · rcases hr.masks with ⟨-, hf'⟩ | ⟨hhd, -⟩
    · rw [hf']; exact hf0
    · exact (hact hhd).elim

end Clauses

/-! ## `ringLinked` after the release -/

theorem nodup_getElem_inj {L : List (BitVec 64)} (hnd : L.Nodup) {i j : Nat} (hi : i < L.length)
    (hj : j < L.length) (h : L[i] = L[j]) : i = j := by
  have h1 := hnd.idxOf_getElem i hi
  have h2 := hnd.idxOf_getElem j hj
  rw [h] at h1; rw [← h1, h2]

theorem erase_getElem_eq_eraseIdx {L : List (BitVec 64)} (hnd : L.Nodup) {k : Nat}
    (hk : k < L.length) : L.erase L[k] = L.eraseIdx k := by
  induction L generalizing k with
  | nil => cases hk
  | cons a t ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hk' : k < t.length := by simpa using hk
      have ha : a ≠ t[k] := fun h => (List.nodup_cons.1 hnd).1 (h ▸ List.getElem_mem hk')
      simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
      rw [List.erase_cons_tail (by simpa using ha), ih (List.nodup_cons.1 hnd).2 hk']

theorem dequeueMeta_links {g x : Meta} (hx : x.addr ≠ g.addr) :
    (dequeueMeta g x).prev = (if x.addr = g.next then g.prev else x.prev) ∧
      (dequeueMeta g x).next = (if x.addr = g.prev then g.next else x.next) := by
  unfold dequeueMeta
  simp only [hx, if_false]
  constructor <;> (split <;> split <;> rfl)

section Linked

variable (hwf : HeapWF E H) {g : Meta} (hg : g ∈ H.metas)
include hwf hg

/-- A meta that is neither of `g`'s neighbours keeps its links. -/
theorem links_kept {x0 x : Meta} (hr : RelMeta H g x0 x) (hp : x0.addr ≠ g.prev)
    (hn : x0.addr ≠ g.next) : x.prev = x0.prev ∧ x.next = x0.next := by
  rw [hr.prev, hr.next, dequeueMeta_other hp hn hr.ne]; exact ⟨rfl, rfl⟩

/-- A member of another ring than `g`'s, or of `g`'s ring when `g` is not on it, is neither of
`g`'s neighbours. -/
theorem not_neighbour {sc : Nat} {x0 : Meta} (hx0 : x0 ∈ H.metas) (hin : x0.addr ∈ H.rings sc)
    (hcase : sc ≠ g.sc ∨ g.addr ∉ H.rings g.sc) : x0.addr ≠ g.prev ∧ x0.addr ≠ g.next := by
  have hne0 : x0.addr ≠ 0 := hwf.layout.meta_ne_zero (List.mem_append_left _ (List.mem_map_of_mem hx0))
  have hgn := hwf.neighbours hg
  by_cases hgr : g.addr ∈ H.rings g.sc
  · have hsc : sc ≠ g.sc := by rcases hcase with h | h; exact h; exact absurd hgr h
    obtain ⟨hp, hn⟩ := hgn.1 hgr
    exact ⟨fun h => hsc (hwf.ring_unique hin (h ▸ hp)), fun h => hsc (hwf.ring_unique hin (h ▸ hn))⟩
  · obtain ⟨hp, hn⟩ := hgn.2 hgr
    exact ⟨by rw [hp]; exact hne0, by rw [hn]; exact hne0⟩

theorem ringLinked_release (sc : Nat) (i : Nat)
    (hi : i < ((dropMeta (unring H g) g).rings sc).length) :
    ∃ x ∈ (dropMeta (unring H g) g).metas, x.addr = ((dropMeta (unring H g) g).rings sc)[i] ∧
      x.prev = ((dropMeta (unring H g) g).rings sc).getD
        ((i + ((dropMeta (unring H g) g).rings sc).length - 1) %
          ((dropMeta (unring H g) g).rings sc).length) 0 ∧
      x.next = ((dropMeta (unring H g) g).rings sc).getD
        ((i + 1) % ((dropMeta (unring H g) g).rings sc).length) 0 := by
  generalize hR : (dropMeta (unring H g) g).rings sc = R at hi ⊢
  rw [rings_release hwf hg] at hR
  -- a ring the release leaves alone
  have unchanged : H.rings sc = R → (sc ≠ g.sc ∨ g.addr ∉ H.rings g.sc) →
      ∃ x ∈ (dropMeta (unring H g) g).metas, x.addr = R[i] ∧
        x.prev = R.getD ((i + R.length - 1) % R.length) 0 ∧
        x.next = R.getD ((i + 1) % R.length) 0 := by
    intro heq hcase
    subst heq
    obtain ⟨x0, hx0, hxa, hxp, hxn⟩ := hwf.ringLinked sc i hi
    have hin : x0.addr ∈ H.rings sc := by rw [hxa]; exact List.getElem_mem _
    have hne : x0.addr ≠ g.addr := by
      intro h
      have hsc := hwf.ring_sc hg (h ▸ hin)
      rcases hcase with hc | hgr
      · exact hc hsc
      · subst hsc; exact hgr (h ▸ hin)
    obtain ⟨x, hx, hr⟩ := mem_of_rel hwf hg hx0 hne
    obtain ⟨hp, hn⟩ := not_neighbour hwf hg hx0 hin hcase
    obtain ⟨ep, en⟩ := links_kept hwf hg hr hp hn
    exact ⟨x, hx, by rw [hr.shape.addr]; exact hxa, by rw [ep]; exact hxp, by rw [en]; exact hxn⟩
  split at hR
  · next hsc =>
    by_cases hgr : g.addr ∈ H.rings g.sc
    · -- `g` leaves its ring
      obtain ⟨k, hk, hkg⟩ := List.getElem_of_mem hgr
      have hnd := hwf.rings_nodup (hwf.ringClass g.sc g.addr hgr).1
      have hE : (H.rings g.sc).erase g.addr = (H.rings g.sc).eraseIdx k := by
        rw [← hkg]; exact erase_getElem_eq_eraseIdx hnd hk
      rw [hE] at hR
      subst hR
      have hlen : ((H.rings g.sc).eraseIdx k).length = (H.rings g.sc).length - 1 := by
        rw [List.length_eraseIdx, if_pos hk]
      have hi' : i < (H.rings g.sc).length - 1 := by rw [← hlen]; exact hi
      have h2 : 2 ≤ (H.rings g.sc).length := by omega
      have hcyc := cyc_erase hk h2 hi'
      have ho : (if i < k then i else i + 1) < (H.rings g.sc).length := by split <;> omega
      have hok : (if i < k then i else i + 1) ≠ k := by split <;> omega
      obtain ⟨x0, hx0, hxa, hxp, hxn⟩ := hwf.ringLinked g.sc _ ho
      have hne : x0.addr ≠ g.addr := by
        rw [hxa, ← hkg]; exact fun h => hok (nodup_getElem_inj hnd ho hk h)
      obtain ⟨g', hg', hga, hgp, hgn⟩ := hwf.ringLinked g.sc k hk
      have hgg := hwf.layout.meta_unique hg hg' (hga.trans hkg)
      subst hgg
      obtain ⟨x, hx, hr⟩ := mem_of_rel hwf hg hx0 hne
      obtain ⟨dp, dn⟩ := dequeueMeta_links (g := g') hne
      have hn0 : 0 < (H.rings g'.sc).length := by omega
      have iff_idx : ∀ p, p < (H.rings g'.sc).length →
          (x0.addr = (H.rings g'.sc).getD p 0 ↔ (if i < k then i else i + 1) = p) := by
        intro p hp
        rw [hxa, getD_of_lt hp]
        exact ⟨fun h => nodup_getElem_inj hnd ho hp h, fun h => by subst h; rfl⟩
      refine ⟨x, hx, ?_, ?_, ?_⟩
      · rw [hr.shape.addr, hxa, ← getD_of_lt hi 0, hcyc.1, getD_of_lt ho]
      · rw [hlen, hr.prev, dp, hcyc.2.2, hgn, hgp]
        by_cases hc : (if i < k then i else i + 1) = (k + 1) % (H.rings g'.sc).length
        · rw [if_pos ((iff_idx _ (Nat.mod_lt _ hn0)).2 hc), if_pos hc]
        · rw [if_neg (fun h => hc ((iff_idx _ (Nat.mod_lt _ hn0)).1 h)), if_neg hc, hxp]
      · rw [hlen, hr.next, dn, hcyc.2.1, hgp, hgn]
        by_cases hc : (if i < k then i else i + 1) = (k + (H.rings g'.sc).length - 1) %
            (H.rings g'.sc).length
        · rw [if_pos ((iff_idx _ (Nat.mod_lt _ hn0)).2 hc), if_pos hc]
        · rw [if_neg (fun h => hc ((iff_idx _ (Nat.mod_lt _ hn0)).1 h)), if_neg hc, hxn]
    · rw [List.erase_of_not_mem hgr, ← hsc] at hR
      exact unchanged hR (Or.inr hgr)
  · next hsc => exact unchanged hR (Or.inl hsc)

end Linked

/-! ## Fields after the release -/

theorem metaFieldsOf_ranges {x y : Meta} (h : x.addr = y.addr) :
    (HeapState.metaFieldsOf x).map Field.range = (HeapState.metaFieldsOf y).map Field.range := by
  unfold HeapState.metaFieldsOf; simp [Field.range, h]

section Fields

variable (hwf : HeapWF E H) {g : Meta} (hg : g ∈ H.metas)
include hwf hg

/-- **A field after the release has a twin before it**, with the same range: itself, unless it
is a context field (values move with the rings) or a field of an updated meta. -/
theorem fields_release_twin {f : Field} (hf : f ∈ (dropMeta (unring H g) g).fields) :
    ∃ f0 ∈ H.fields, f0.range = f.range ∧
      (f0 = f ∨ f ∈ (dropMeta (unring H g) g).ctxFields ∨
        ∃ y ∈ (dropMeta (unring H g) g).metas, f ∈ HeapState.metaFieldsOf y) := by
  obtain ⟨ectx, eareas, efrees, -, -⟩ := unring_parts H g
  rcases HeapState.fields_cases hf with h | h
  · have hr : f.range ∈ H.ctxFields.map Field.range := by
      rw [← HeapState.ctxFields_ranges (dropMeta (unring H g) g) H]; exact List.mem_map_of_mem h
    obtain ⟨f0, hf0, hr0⟩ := List.mem_map.1 hr
    exact ⟨f0, HeapState.ctx_mem_fields hf0, hr0, Or.inr (Or.inl h)⟩
  · unfold HeapState.fieldsWithout at h
    simp only [List.mem_append] at h
    have toH : ∀ {f : Field}, f ∈ H.fields → ∃ f0 ∈ H.fields, f0.range = f.range ∧
        (f0 = f ∨ f ∈ (dropMeta (unring H g) g).ctxFields ∨
          ∃ y ∈ (dropMeta (unring H g) g).metas, f ∈ HeapState.metaFieldsOf y) :=
      fun {f} hf => ⟨f, hf, rfl, Or.inl rfl⟩
    rcases h with ((((((hs | hs) | har) | hme) | hfr) | hgz) | hsl) | ht
    · exact toH (by unfold HeapState.fields; simp only [List.mem_append]
                    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hs))))))))
    · exact toH (by unfold HeapState.fields; simp only [List.mem_append]
                    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hs))))))))
    · have : f ∈ H.areaFields := by
        unfold HeapState.areaFields at har ⊢; unfold dropMeta at har
        rw [eareas, ectx] at har; exact har
      exact toH (by unfold HeapState.fields; simp only [List.mem_append]
                    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr this))))))
    · obtain ⟨y, hy, hfy⟩ := List.mem_flatMap.1 hme
      have hy1 : y ∈ (dropMeta (unring H g) g).metas := (List.mem_filter.1 hy).1
      obtain ⟨y0, hr⟩ := rel_of_mem hwf hg hy1
      have hrg : f.range ∈ (HeapState.metaFieldsOf y0).map Field.range := by
        rw [← metaFieldsOf_ranges hr.shape.addr]; exact List.mem_map_of_mem hfy
      obtain ⟨f0, hf0, hr0⟩ := List.mem_map.1 hrg
      exact ⟨f0, HeapState.mem_fields_meta hr.mem hf0, hr0, Or.inr (Or.inr ⟨y, hy1, hfy⟩)⟩
    · obtain ⟨y, hy, hfy⟩ := List.mem_flatMap.1 hfr
      have hyH : y ∈ H.frees := by
        have := (List.mem_filter.1 hy).1; unfold dropMeta at this; rwa [efrees] at this
      exact toH (by
        unfold HeapState.fields HeapState.freeMetaFields; simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨y, hyH, hfy⟩)))))
    all_goals
      have hz : f ∈ (dropMeta (unring H g) g).groupZoneFields := by
        unfold HeapState.groupZoneFields; simp only [List.mem_append]
        first
        | exact Or.inl (Or.inl hgz)
        | exact Or.inl (Or.inr hsl)
        | exact Or.inr ht
      have hzH : f ∈ H.groupZoneFields := by
        rw [← HeapState.groupZone_unring H g]; exact HeapState.groupZone_dropMeta_sub hz
      exact toH (by
        unfold HeapState.groupZoneFields at hzH; unfold HeapState.fields
        simp only [List.mem_append] at hzH ⊢
        rcases hzH with (h | h) | h
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h)

theorem allocsApart_release {a : Range} (ha : a ∈ (dropMeta (unring H g) g).allocs) {f : Field}
    (hf : f ∈ (dropMeta (unring H g) g).fields) : NumDisjoint a f.range := by
  have haH : a ∈ H.allocs := by
    unfold HeapState.allocs at ha ⊢
    obtain ⟨s, hs, hsa⟩ := List.mem_filterMap.1 ha
    exact List.mem_filterMap.2 ⟨s, slots_release_sub hwf hg hs, hsa⟩
  obtain ⟨f0, hf0, hr0, -⟩ := fields_release_twin hwf hg hf
  rw [← hr0]; exact hwf.allocsApart a haH f0 hf0

theorem headerExcl_release {x : Meta} (hx : x ∈ (dropMeta (unring H g) g).metas) {f : Field}
    (hf : f ∈ (dropMeta (unring H g) g).fields) :
    f = ⟨x.group, 8, x.addr⟩ ∨ NumDisjoint f.range (x.group, 8) := by
  have hl := hwf.layout
  obtain ⟨x0, hr⟩ := rel_of_mem hwf hg hx
  have hxg := hr.shape.group
  have hxa := hr.shape.addr
  rw [hxg, hxa]
  obtain ⟨f0, hf0, hr0, hcase⟩ := fields_release_twin hwf hg hf
  rcases hwf.headerExcl x0 hr.mem f0 hf0 with he | hd
  · -- the twin is `x0`'s back-pointer
    rcases hcase with rfl | hc | ⟨y, hy, hfy⟩
    · exact Or.inl he
    all_goals exfalso
    all_goals
      have hhd : (⟨x0.group, 8, x0.addr⟩ : Field) ∈ H.groupZoneFields := by
        unfold HeapState.groupZoneFields HeapState.groupFields
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨x0, hr.mem, by
          simp [HeapState.groupFieldsOf]⟩))
      obtain ⟨rg, hrg, ⟨o, hko⟩, h1, h2⟩ := hl.groupZone _ hhd
      have wf : Within f.range rg.range := by
        rw [← hr0, he]; exact ⟨h1, h2⟩
      have hw8 : f.range.2 = 8 := by rw [← hr0, he]; rfl
    · have wc := ctxField_within hc
      have := NumDisjoint.within wf wc (hl.regionsCtx rg hrg)
      unfold NumDisjoint at this; unfold Within at wf wc; omega
    · obtain ⟨y0, hry⟩ := rel_of_mem hwf hg hy
      have hyA : y.addr ∈ H.metaAddrs ++ H.freeAddrs := by
        rw [hry.shape.addr]; exact List.mem_append_left _ (List.mem_map_of_mem hry.mem)
      obtain ⟨r, hr', hk, hw, -⟩ := hl.struct_within hyA
      have hne : r ≠ rg := by intro h; rw [h] at hk; rw [hk] at hko; cases hko
      have wm := Within.trans (metaField_within (hl.struct_low hyA) hfy) hw
      have := NumDisjoint.within wf wm (hl.regions_disjoint hrg hr' (Ne.symm hne))
      unfold NumDisjoint at this; unfold Within at wf wm; omega
  · exact Or.inr (hr0 ▸ hd)

end Fields

/-- **`HeapWF` after the release**: removing a group with no occupied slot from its ring and from
the metas keeps the heap well formed. This is the heap the recursive call of a nested
`free_group` starts from. -/
theorem HeapWF.release (hwf : HeapWF E H) {g : Meta} (hg : g ∈ H.metas)
    (hns : ∀ s ∈ H.slots, s.owner ≠ g.addr) : HeapWF E (dropMeta (unring H g) g) := by
  have hl := hwf.layout
  have hl1 : HeapLayout E (dropMeta (unring H g) g) := (hl.unringed g).dropped g
  obtain ⟨ectx, eareas, efrees, eregions, eslots⟩ := unring_parts H g
  have e1ctx : (dropMeta (unring H g) g).ctx = H.ctx := ectx
  have e1areas : (dropMeta (unring H g) g).areas = H.areas := eareas
  have e1frees : (dropMeta (unring H g) g).frees = H.frees := efrees
  have e1regions : (dropMeta (unring H g) g).regions = H.regions := eregions
  have hsub : ((dropMeta (unring H g) g).slots).Sublist H.slots := by
    unfold dropMeta; rw [eslots]; exact List.filter_sublist
  refine ⟨?_, ?_, hl1.areaAligned, hl1.areaRegion, ?_, hl1.issued, hl1.metasNodup, ?_, ?_,
    fun x hx => metaOk_release hwf hg hx, (fun _ hx cls => by
      obtain ⟨x0, hr⟩ := rel_of_mem hwf hg hx
      exact hwf.boundsOfWord hr.mem hr.shape.word cls), (fun _ hx => by
      obtain ⟨x0, hr⟩ := rel_of_mem hwf hg hx
      have safe := hwf.reuseSafe x0 hr.mem
      rcases hr.masks with ⟨a, f⟩ | ⟨_, _, a, f⟩
      · exact safe.of_masks hr.shape a f
      · exact safe.of_activation hr.shape a f), fun x hx => groupOk_release hwf hg hns hx,
    fun s hs => slotOk_release hwf hg hns hs, ?_, fun sc a ha => ringClass_release hwf hg ha,
    fun sc i hi => ringLinked_release hwf hg sc i hi, ?_, ?_,
    fun sc a ha x hx hxa => ringTail_release hwf hg ha hx hxa,
    fun sc => ringPartial_release hwf hg sc, fun x hx hxr => offRing_release hwf hg hx hxr,
    ?_, ?_, ?_, hl1.regionsDisjoint, hl1.regionsLow, hl1.regionsForeign, ?_, hl1.regionsCtx,
    fun a ha f hf => allocsApart_release hwf hg ha hf, fun a ha => ?_, hl1.groupZone,
    fun x hx f hf => headerExcl_release hwf hg hx hf, hl1.staticApart,
    by rw [e1regions]; exact hwf.regionsPos,
    by rw [e1regions]; exact hwf.regionsAboveZero,
    by rw [e1regions]; exact hwf.regionsBelowTaskSize⟩
  · rw [e1ctx]; exact hwf.init
  · intro h0
    have h0' : H.ctx.initDone = 0 := by rw [← e1ctx]; exact h0
    exact absurd ((hwf.empty h0').2.1 ▸ hg) List.not_mem_nil
  · rw [e1areas]; exact hwf.areasNodup
  · rw [e1ctx]; exact hwf.availCount
  · unfold HeapState.tail; rw [e1ctx, e1areas]; exact hwf.availMeta
  · exact (hsub.map _).nodup hwf.slotKeys
  · intro i hi
    have := hwf.freeLinked i (by rw [← e1frees]; exact hi)
    simp only [HeapState.freeAddrs, e1frees] at this ⊢
    exact this
  · refine (flatMap_sublist fun sc _ => ?_).nodup hwf.ringsNodup
    rw [rings_release hwf hg]; split
    · next h => rw [h]; exact List.erase_sublist
    · exact List.Sublist.refl _
  · rw [e1ctx, e1regions]; exact hwf.reserve
  · rw [e1ctx]; exact hwf.reserveAligned
  · rw [e1ctx]; exact hwf.brkOk
  · rw [e1regions]; exact hwf.regionsCode
  · have haH : a ∈ H.allocs := by
      unfold HeapState.allocs at ha ⊢
      obtain ⟨s, hs, hsa⟩ := List.mem_filterMap.1 ha
      exact List.mem_filterMap.2 ⟨s, slots_release_sub hwf hg hs, hsa⟩
    rw [e1regions]; exact hwf.allocsGroup a haH

end ProvableZdr.Mallocng
