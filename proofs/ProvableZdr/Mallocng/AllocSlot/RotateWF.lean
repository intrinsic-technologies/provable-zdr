import ProvableZdr.Mallocng.AllocSlot.RotateList
import ProvableZdr.Mallocng.AllocSlot.HeadState

/-! Moving a head with only freed slots to the back of its class ring. Only
the context's head pointer changes in memory. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c (NumDisjoint KeptBytes AllInjective)

private theorem rotated_fields {H : HeapState} {sc rest f} (hf : f ∈ (H.setRing sc rest).fields) :
    f ∈ H.fields ∨ f ∈ (H.setRing sc rest).ctxFields := by
  rw [HeapState.fields_setRing] at hf
  unfold HeapState.fields
  simp only [List.mem_append] at hf ⊢
  grind

/-- Re-indexing the same cyclic list preserves membership, cyclic neighbours,
and the at-most-one-partially-active-group invariant. The old head satisfies
the mask obligation for a tail member. -/
theorem rotate_wf {E H g rest} (wf : HeapWF E H) (member : g ∈ H.metas)
    (head : H.rings g.sc = g.addr :: rest) (empty : g.avail = 0) (freed : g.freed ≠ 0) :
    HeapWF E (H.setRing g.sc (rest ++ [g.addr])) := by
  let X := H.setRing g.sc (rest ++ [g.addr])
  change HeapWF E X
  have ringEq (sc : Nat) (other : sc ≠ g.sc) : X.rings sc = H.rings sc := by simp [X, HeapState.setRing, other]
  have metas : X.metas = H.metas := rfl
  have rotated : X.rings g.sc = rest ++ [g.addr] := by simp [X, HeapState.setRing]
  have perm (sc : Nat) : (X.rings sc).Perm (H.rings sc) := by
    by_cases hit : sc = g.sc
    · subst sc; rw [rotated, head]; exact List.perm_append_singleton _ _
    · rw [ringEq sc hit]
  have every (l : List Nat) : (l.flatMap X.rings).Perm (l.flatMap H.rings) := by
    induction l with
    | nil => exact .refl _
    | cons sc tl ih => exact (perm sc).append ih
  have allRings : X.ringed.Perm H.ringed := every _
  refine ⟨wf.init, fun h0 => absurd ((wf.empty h0).2.1 ▸ member) List.not_mem_nil, wf.areaAligned,
    wf.areaRegion, wf.areasNodup, wf.issued, wf.metasNodup, wf.availCount, wf.availMeta,
    wf.metaOk, wf.classBounds, wf.reuseSafe, wf.groupOk, wf.slotOk, wf.slotKeys, ?_, ?_, wf.freeLinked, allRings.symm.nodup wf.ringsNodup,
    ?_, ?_, ?_, wf.reserve, wf.reserveAligned, wf.brkOk, wf.regionsDisjoint, wf.regionsLow, wf.regionsForeign,
    wf.regionsCode, wf.regionsCtx, ?_, wf.allocsGroup, wf.groupZone, ?_, wf.staticApart, wf.regionsPos, wf.regionsAboveZero, wf.regionsBelowTaskSize⟩
  · intro sc a ha; exact wf.ringClass sc a ((perm _).mem_iff.mp ha)
  · intro sc i hi
    by_cases eq : sc = g.sc
    · subst sc; simpa only [rotated, metas] using rotated_links wf head i (rotated ▸ hi)
    · simpa only [ringEq sc eq, metas] using wf.ringLinked sc i (ringEq sc eq ▸ hi)
  · intro sc a ha x hx atAddr
    by_cases eq : sc = g.sc
    · subst sc
      have within : a ∈ rest ++ [g.addr] := rotated ▸ List.mem_of_mem_tail ha
      rcases List.mem_append.mp within with prev | moved
      · exact wf.ringTail _ _ (by rw [head]; exact prev) x hx atAddr
      · obtain rfl := List.mem_singleton.mp moved
        obtain rfl := wf.layout.meta_unique member hx atAddr
        exact ⟨empty, freed⟩
    · exact wf.ringTail _ _ (by rwa [← ringEq sc eq]) x hx atAddr
  · intro sc
    exact ((perm sc).filter (fun a => H.metas.any fun x => x.addr == a && decide (x.activeIdx < x.lastIdx))).length_eq ▸ wf.ringPartial sc
  · intro x hx off; exact wf.offRing x hx (fun h => off (allRings.mem_iff.mpr h))
  · intro a ha f hf
    rcases rotated_fields hf with old | context
    · exact wf.allocsApart a ha f old
    · obtain ⟨old, atCtx, range⟩ := ctxField_range (H := H) context
      rw [← range]
      exact wf.allocsApart a ha old (by unfold HeapState.fields; simp only [List.mem_append, atCtx, or_true, true_or])
  · intro x hx f hf
    rcases rotated_fields hf with old | context
    · exact wf.headerExcl x hx f old
    · right
      have gz : (⟨x.group, 8, x.addr⟩ : Field) ∈ H.groupZoneFields :=
        List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨x, hx, by simp [HeapState.groupFieldsOf]⟩))
      obtain ⟨r, hr, _, lo, hi⟩ := wf.groupZone _ gz
      exact NumDisjoint.within (ctxField_within context) (show Within (x.group, 8) r.range from ⟨lo, hi⟩)
        (wf.regionsCtx r hr).symm

theorem rotate_inv {E H g rest m} (inv : HeapInv E m H) (inj : AllInjective m) (member : g ∈ H.metas)
    (head : H.rings g.sc = g.addr :: rest) (empty : g.avail = 0) (freed : g.freed ≠ 0) :
    let r := rest ++ [g.addr]
    HeapInv E (memStore m (activeAddr g.sc) (r.headD 0)) (H.setRing g.sc r) := by
  have cls := (inv.1.ringClass _ _ (head ▸ List.mem_cons_self)).1
  refine ⟨rotate_wf inv.1 member head empty freed, HeapMem.setActive inv.1.layout inv.2.1 inj cls _, ?_⟩
  have data := inv.2.2.of_kept (KeptBytes.store m (activeAddr g.sc) ((rest ++ [g.addr]).headD 0))
  exact ⟨data.budget, data.noFile, data.regionsAnon, data.foreignMapped, data.brk⟩

end ProvableZdr.Mallocng.AllocSlot
