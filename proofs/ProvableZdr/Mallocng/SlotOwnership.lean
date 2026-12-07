import ProvableZdr.Mallocng.GroupGeometry

/-! Slot ownership through nested groups. At a byte covered by a child group, its parent's
slot is uniquely determined. Descending from the mapped root therefore identifies one slot. -/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs

/-- The end of the preceding slot has a four-byte trailer. The last three bytes before
a slot boundary are available to the following slot's header. -/
def Meta.slotContains (g : Meta) (i x : Nat) : Prop :=
  g.group.toNat + 16 + g.stride * i ≤ x + 3 ∧ x + 3 < g.group.toNat + 16 + g.stride * (i + 1)

private def covers (g : Meta) (x : Nat) (padding : Nat := 3) : Prop :=
  g.group.toNat ≤ x ∧ x + padding < g.group.toNat + 16 + g.stride * (g.lastIdx + 1)

private structure Child (H : HeapState) (p g : Meta) where
  slot : Slot
  mem : slot ∈ H.slots
  owner : p.addr = slot.owner
  occ : slot.occ = .group g.addr
  ptr : slot.ptr = g.group
  fits : 16 * slot.offset + 16 + g.stride * (g.lastIdx + 1) ≤ p.stride * (slot.idx + 1)

private theorem Child.geom {E H p g} (edge : Child H p g) (wf : HeapWF E H) (hp : p ∈ H.metas) :
    SlotGeom p edge.slot := by
  obtain ⟨q, hq, owner, geom⟩ := wf.slotOk edge.slot edge.mem
  obtain rfl := wf.layout.meta_unique hp hq (owner.trans edge.owner.symm)
  exact geom

private theorem Child.contains {E H p g x} (edge : Child H p g) (wf : HeapWF E H) (hp : p ∈ H.metas)
    (atByte : covers g x) : p.slotContains edge.slot.idx x := by
  have geom := edge.geom wf hp
  have ptr := geom.ptrNat wf hp
  rw [edge.ptr] at ptr
  have fits := edge.fits
  have lo := geom.inSlot.1
  unfold covers at atByte
  unfold Meta.slotContains
  omega

private theorem covers_of_slot {g : Meta} {i x : Nat} (idx : i ≤ g.lastIdx) (atByte : g.slotContains i x) :
    covers g x := by
  have upper : g.stride * (i + 1) ≤ g.stride * (g.lastIdx + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ idx)
  unfold Meta.slotContains at atByte
  unfold covers
  omega

private theorem idx_eq {g : Meta} {i j x : Nat} (a : g.slotContains i x) (b : g.slotContains j x) :
    i = j := by
  unfold Meta.slotContains at *
  apply Nat.le_antisymm <;> apply Nat.le_of_not_gt <;> intro lt
  · have : g.stride * (j + 1) ≤ g.stride * i := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt lt)
    omega
  · have : g.stride * (i + 1) ≤ g.stride * j := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt lt)
    omega

private inductive Path (H : HeapState) : Meta → Meta → Prop
  | here (g) : Path H g g
  | child {p c g} (hp : p ∈ H.metas) (hc : c ∈ H.metas) (edge : Child H p c)
      (rest : Path H c g) : Path H p g

private theorem rooted {E H} (wf : HeapWF E H) (g : Meta) (hg : g ∈ H.metas) :
    ∃ root ∈ H.metas, root.maplen ≠ 0 ∧ Path H root g := by
  by_cases map : g.maplen ≠ 0
  · exact ⟨g, hg, map, .here _⟩
  obtain ⟨s, hs, occ, ptr, p, hp, owner, sc, fits⟩ := (wf.groupOk g hg).2.2 (by omega)
  obtain ⟨root, hr, mr, path⟩ := rooted wf p hp
  have edge : Child H p g := ⟨s, hs, owner, occ, ptr, fits⟩
  have extend {r q : Meta} (path : Path H r q) (hq : q ∈ H.metas) (edge : Child H q g) : Path H r g := by
    induction path with
    | here => exact .child hq hg edge (.here _)
    | child hp hc first rest ih => exact .child hp hc first (ih hq edge)
  exact ⟨root, hr, mr, extend path hp edge⟩
termination_by 64 - g.sc
decreasing_by have := Nat.mod_lt (p.word.toNat / 64) (by decide : 0 < 64); unfold Meta.sc at *; omega

private theorem Path.cover {E H r g x padding} (path : Path H r g) (wf : HeapWF E H) (atByte : covers g x padding) :
    covers r x padding := by
  induction path with
  | here => exact atByte
  | @child p c g hp hc edge rest ih =>
    have hit := ih atByte
    have geometry := edge.geom wf hp
    have ptr := geometry.ptrNat wf hp
    rw [edge.ptr] at ptr
    have bound := edge.fits
    have upper : p.stride * (edge.slot.idx + 1) ≤ p.stride * (p.lastIdx + 1) :=
      Nat.mul_le_mul_left p.stride (Nat.succ_le_succ geometry.idxLe)
    unfold covers at hit ⊢
    omega

private def terminal (H : HeapState) (g : Meta) (x : Nat) (padding : Nat := 3) : Prop :=
  ∀ {c : Meta}, c ∈ H.metas → Child H g c → ¬ covers c x padding

private theorem terminal_unique_from {E H r g h x leftPad rightPad} (wf : HeapWF E H) (a : Path H r g)
    (b : Path H r h) (left : 3 ≤ leftPad) (right : 3 ≤ rightPad) (ag : covers g x leftPad) (ah : covers h x rightPad)
    (tg : terminal H g x rightPad) (th' : terminal H h x leftPad) :
    g = h := by
  induction a with
  | here =>
    cases b with
    | here => rfl
    | child hp hc edge rest => exact (tg hc edge (rest.cover wf ah)).elim
  | @child p c g hp hc edge rest ih =>
    cases b with
    | here => exact (th' hc edge (rest.cover wf ag)).elim
    | @child _ d _ _ hd other tail =>
      have old {q : Meta} {pad : Nat} (enough : 3 ≤ pad) (h : covers q x pad) : covers q x := ⟨h.1, by have := h.2; omega⟩
      have sameIdx := idx_eq (edge.contains wf hp (old left (rest.cover wf ag))) (other.contains wf hp (old right (tail.cover wf ah)))
      have sameSlot := inj_of_nodup_map wf.slotKeys edge.mem other.mem
        (Prod.ext (edge.owner.symm.trans other.owner) sameIdx)
      have addr : c.addr = d.addr := Occupant.group.inj (edge.occ.symm.trans (sameSlot ▸ other.occ))
      obtain rfl := wf.layout.meta_unique hd hc addr
      exact ih tail ag tg

private theorem terminal_unique {E H g h x leftPad rightPad} (wf : HeapWF E H) (hg : g ∈ H.metas) (hh : h ∈ H.metas)
    (left : 3 ≤ leftPad) (right : 3 ≤ rightPad) (ag : covers g x leftPad) (ah : covers h x rightPad)
    (tg : terminal H g x rightPad) (th' : terminal H h x leftPad) : g = h := by
  obtain ⟨a, ha, ma, pa⟩ := rooted wf g hg
  obtain ⟨b, hb, mb, pb⟩ := rooted wf h hh
  obtain ⟨⟨ap, ar⟩, _, af⟩ := (wf.groupOk a ha).2.1 ma
  obtain ⟨⟨bp, br⟩, _, bf⟩ := (wf.groupOk b hb).2.1 mb
  have aa := pa.cover wf ag
  have bb := pb.cover wf ah
  have eq : (⟨a.group, a.maplen * 4096, ap, .group a.addr⟩ : Region) =
      ⟨b.group, b.maplen * 4096, bp, .group b.addr⟩ := by
    apply Classical.byContradiction
    intro ne
    have apart := wf.layout.regions_disjoint ar br ne
    unfold covers at aa bb
    simp only [ProvableZdr.Llama2c.NumDisjoint, Region.range] at apart
    omega
  have addr := RegionKind.group.inj (congrArg Region.kind eq)
  obtain rfl := wf.layout.meta_unique hb ha addr
  exact terminal_unique_from wf pa pb left right ag ah tg th'

/-- The candidate slot contains no nested child covering this header byte. At free the
pointer is the occupied slot's own pointer. At allocation the selected index is unoccupied. -/
private theorem header_terminal {E H g i p x} (wf : HeapWF E H) (hg : g ∈ H.metas)
    (atByte : g.slotContains i x) (before : x < p)
    (vacantOrOwn : ∀ s ∈ H.slots, g.addr = s.owner → i = s.idx → s.ptr.toNat = p) :
    terminal H g x := by
  intro c hc edge covered
  have idx := idx_eq atByte (edge.contains wf hg covered)
  have eq := vacantOrOwn edge.slot edge.mem edge.owner idx
  rw [edge.ptr] at eq
  exact (Nat.not_le_of_gt before) (eq ▸ covered.1)

/-- An aligned in-slot pointer's three writable header bytes cannot contain another
slot's pointer header or the end sentinel of a live allocation. The same index condition
admits either a fresh slot or its current pointer. -/
theorem HeapWF.headerByte_owner {E H g i p x} (wf : HeapWF E H) (hg : g ∈ H.metas)
    (idx : i ≤ g.lastIdx) (atByte : g.slotContains i x) (before : x < p)
    (own : ∀ s ∈ H.slots, g.addr = s.owner → i = s.idx → s.ptr.toNat = p)
    {h s} (hh : h ∈ H.metas) (hs : s ∈ H.slots) (owner : h.addr = s.owner)
    (geom : SlotGeom h s) (other : h.slotContains s.idx x)
    (outer : x < s.ptr.toNat ∨ ∃ n, s.occ = .user n) : g = h ∧ i = s.idx := by
  have term : terminal H h x := by
    intro c hc edge covered
    have same := idx_eq other (edge.contains wf hh covered)
    have eq := inj_of_nodup_map wf.slotKeys hs edge.mem (Prod.ext (owner.symm.trans edge.owner) same)
    rcases outer with before | ⟨n, user⟩
    · have ptr := eq ▸ edge.ptr
      exact (Nat.not_le_of_gt before) (by rw [ptr]; exact covered.1)
    · have occ := eq ▸ edge.occ
      rw [user] at occ; cases occ
  obtain rfl := terminal_unique wf hg hh (Nat.le_refl 3) (Nat.le_refl 3) (covers_of_slot idx atByte) (covers_of_slot geom.idxLe other)
    (header_terminal wf hg atByte before own) term
  exact ⟨rfl, idx_eq atByte other⟩

/-- A byte before the permanent end check, with room for the following three bytes,
cannot be the permanent check at any boundary of the same group. -/
private theorem missBoundary {g : Meta} {i x : Nat} (beginAt : g.group.toNat + 16 + g.stride * i ≤ x + 3)
    (beforeEnd : x + 4 < g.group.toNat + 16 + g.stride * (i + 1)) (j : Nat) :
    x + 4 ≠ g.group.toNat + 16 + g.stride * j := by
  by_cases h : j ≤ i
  · have h' := Nat.mul_le_mul_left g.stride h
    omega
  · have h' : g.stride * (i + 1) ≤ g.stride * j := Nat.mul_le_mul_left _ (by omega)
    omega

/-- No group back-pointer, active byte or permanent boundary check can cover a byte
of the writable part of a vacant slot. A nested group's last check may coincide with
its parent's last check, so the writable part stops strictly before that byte. -/
theorem HeapWF.vacant_group_field {E H g i x} (wf : HeapWF E H) (hg : g ∈ H.metas)
    (idx : i ≤ g.lastIdx) (cell : g.slotContains i x)
    (beforeEnd : x + 4 < g.group.toNat + 16 + g.stride * (i + 1))
    (vacant : ∀ s ∈ H.slots, g.addr = s.owner → i ≠ s.idx)
    {h : Meta} (hh : h ∈ H.metas) {f : Field} (field : f ∈ HeapState.groupFieldsOf h) :
    ¬ (f.addr.toNat ≤ x ∧ x < f.addr.toNat + f.width) := by
  intro ⟨lo, hi⟩
  have endH := wf.extentLow hh
  have loc : h.group.toNat ≤ x ∧ (x < h.group.toNat + 9 ∨
      ∃ j ≤ h.lastIdx + 1, x + 4 = h.group.toNat + 16 + h.stride * j) := by
    simp only [HeapState.groupFieldsOf, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at field
    rcases field with (rfl | rfl) | ⟨j, hj, rfl⟩
    · exact ⟨lo, .inl (by dsimp only at hi; omega)⟩
    · have eq : (h.group + 8).toNat = h.group.toNat + 8 := toNat_add_small (c := 8) (by
        unfold Memory.userLimit at endH; omega)
      dsimp only at lo hi
      rw [eq] at lo hi
      exact ⟨by omega, .inl (by omega)⟩
    · have st := wf.slotStartNat hh (show j ≤ h.lastIdx + 1 by omega)
      have low : 4 ≤ (h.slotStart j).toNat := by omega
      have sub : (h.slotStart j - 4).toNat = (h.slotStart j).toNat - 4 := by bv_omega
      dsimp only at lo hi
      rw [sub, st] at lo hi
      exact ⟨by omega, .inr ⟨j, by omega, by omega⟩⟩
  have hg4 : covers g x 4 := by
    have bound : g.stride * (i + 1) ≤ g.stride * (g.lastIdx + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ idx)
    unfold covers
    obtain ⟨start, _⟩ := cell
    omega
  have hh3 : covers h x := by
    refine ⟨loc.1, ?_⟩
    rcases loc.2 with early | ⟨j, bound, eq⟩
    · omega
    · have := Nat.mul_le_mul_left h.stride bound; omega
  have stopG : terminal H g x := header_terminal (p := x + 1) wf hg cell (by omega)
    (fun s hs owner equal => (vacant s hs owner equal).elim)
  have stopH : terminal H h x 4 := by
    intro child hc edge hit
    have geom := edge.geom wf hh
    have ptr := geom.ptrNat wf hh
    rw [edge.ptr] at ptr
    have first := geom.inSlot.1
    have last := edge.fits
    unfold covers at hit
    rcases loc.2 with early | ⟨j, _, eq⟩
    · omega
    · exact missBoundary (g := h) (i := edge.slot.idx) (by omega) (by omega) j eq
  obtain rfl := terminal_unique wf hg hh (by decide : 3 ≤ 4) (Nat.le_refl 3) hg4 hh3 stopG stopH
  rcases loc.2 with early | ⟨j, _, eq⟩
  · have start := cell.1; omega
  · exact missBoundary cell.1 beforeEnd j eq

end ProvableZdr.Mallocng
