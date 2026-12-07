import ProvableZdr.Mallocng.WFRelease

/-!
# What every outcome of `nontrivial_free` keeps

`NtfRel H g idx H' mi` changes no context field it models, no area and no region; its metas are
the old ones (same shape) or fewer, and the free ring gains only old metas; its slots are the old
ones or fewer. It keeps `HeapLayout`.
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint AllInjective KeptBytes)

variable {E : HeapEnv}

theorem freeQueue_parts (H : HeapState) (a : BitVec 64) :
    (freeQueue H a).ctx = H.ctx ∧ (freeQueue H a).areas = H.areas ∧
      (freeQueue H a).regions = H.regions ∧ (freeQueue H a).metas = H.metas ∧
      (freeQueue H a).slots = H.slots := by
  unfold freeQueue; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The facts every outcome keeps. -/
structure NtfKeeps (H H' : HeapState) : Prop where
  ctx : H'.ctx = H.ctx
  areas : H'.areas = H.areas
  regions : H'.regions = H.regions
  addrs : ∀ a ∈ H'.metaAddrs ++ H'.freeAddrs, a ∈ H.metaAddrs ++ H.freeAddrs
  metas : ∀ x ∈ H'.metas, ∃ y ∈ H.metas, SameShape y x
  slots : ∀ s ∈ H'.slots, s ∈ H.slots

theorem NtfKeeps.refl (H : HeapState) : NtfKeeps H H :=
  ⟨rfl, rfl, rfl, fun _ h => h, fun x hx => ⟨x, hx, SameShape.refl x⟩, fun _ h => h⟩

theorem NtfKeeps.trans {H₁ H₂ H₃ : HeapState} (h₁ : NtfKeeps H₁ H₂) (h₂ : NtfKeeps H₂ H₃) :
    NtfKeeps H₁ H₃ :=
  ⟨h₂.ctx.trans h₁.ctx, h₂.areas.trans h₁.areas, h₂.regions.trans h₁.regions,
    fun a ha => h₁.addrs a (h₂.addrs a ha),
    fun x hx => by
      obtain ⟨y, hy, hyx⟩ := h₂.metas x hx
      obtain ⟨z, hz, hzy⟩ := h₁.metas y hy
      exact ⟨z, hz, hzy.trans hyx⟩,
    fun s hs => h₁.slots s (h₂.slots s hs)⟩

theorem NtfKeeps.updMetas (H : HeapState) {Φ : Meta → Meta} (hΦ : ∀ x, SameShape x (Φ x)) :
    NtfKeeps H (H.updMetas Φ) := by
  refine ⟨rfl, rfl, rfl, fun a ha => ?_, fun x hx => ?_, fun _ h => h⟩
  · rw [show (H.updMetas Φ).metaAddrs = H.metaAddrs from HeapLayout.metaAddrs_updMetas hΦ] at ha
    exact ha
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ⟨y, hy, hΦ y⟩

theorem NtfKeeps.setRing (H : HeapState) (sc : Nat) (r : List (BitVec 64)) :
    NtfKeeps H (H.setRing sc r) :=
  ⟨rfl, rfl, rfl, fun _ h => h, fun x hx => ⟨x, hx, SameShape.refl x⟩, fun _ h => h⟩

theorem NtfKeeps.unring (H : HeapState) (g : Meta) : NtfKeeps H (unring H g) := by
  obtain ⟨Φ, hΦ, sc, r, h | h⟩ := unring_eq H g <;> rw [h]
  · exact (NtfKeeps.setRing H sc r).trans (NtfKeeps.updMetas _ hΦ)
  · exact NtfKeeps.refl H

theorem NtfKeeps.dropMeta (H : HeapState) (g : Meta) : NtfKeeps H (dropMeta H g) :=
  ⟨rfl, rfl, rfl, fun a ha => (HeapState.addrs_dropMeta_sublist H g).subset ha,
    fun x hx => ⟨x, (List.mem_filter.1 hx).1, SameShape.refl x⟩,
    fun s hs => (List.mem_filter.1 hs).1⟩

/-- `freeQueue` keeps everything but adds `a` to the free addresses. -/
theorem freeQueue_keeps (H : HeapState) (a : BitVec 64) :
    (freeQueue H a).ctx = H.ctx ∧ (freeQueue H a).areas = H.areas ∧
      (freeQueue H a).regions = H.regions ∧
      (∀ b ∈ (freeQueue H a).metaAddrs ++ (freeQueue H a).freeAddrs,
        b ∈ H.metaAddrs ++ H.freeAddrs ∨ b = a) ∧
      (freeQueue H a).metas = H.metas ∧ (freeQueue H a).slots = H.slots := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := freeQueue_parts H a
  refine ⟨h1, h2, h3, fun b hb => ?_, h4, h5⟩
  rw [freeQueue_addrs] at hb
  rcases List.mem_append.1 hb with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_singleton.1 h)

/-- **Every outcome of `nontrivial_free` keeps the context, areas and regions, and only shrinks
the metas, their addresses and the slots.** -/
theorem NtfRel.keeps {H : HeapState} {g : Meta} {idx : Nat} {H' : HeapState}
    {mi : BitVec 64 × BitVec 64} (h : NtfRel H g idx H' mi) : NtfKeeps H H' := by
  induction h with
  | orOnly => exact NtfKeeps.updMetas _ (orMeta_shape _ _)
  | requeue =>
    unfold queueState
    exact ((NtfKeeps.setRing _ _ _).trans (NtfKeeps.updMetas _ (queueMeta_shape _ _ _))).trans
      (NtfKeeps.updMetas _ (orMeta_shape _ _))
  | @releaseMapped H g idx hg _ _ =>
    have k1 := (NtfKeeps.unring H g).trans (NtfKeeps.dropMeta (unring H g) g)
    obtain ⟨c, ar, rg, ad, me, sl⟩ := freeQueue_keeps (dropMeta (unring H g) g) g.addr
    refine ⟨c.trans k1.ctx, ar.trans k1.areas, rg.trans k1.regions, fun b hb => ?_,
      fun x hx => k1.metas x (me ▸ hx), fun s hs => k1.slots s (sl ▸ hs)⟩
    rcases ad b hb with h | h
    · exact k1.addrs b h
    · subst h; exact List.mem_append_left _ (List.mem_map_of_mem hg)
  | @releaseNested H g idx H'' mi hg hall hmap s hs hocc p hp hpo hrec ih =>
    have k1 := ((NtfKeeps.unring H g).trans (NtfKeeps.dropMeta (unring H g) g)).trans ih
    obtain ⟨c, ar, rg, ad, me, sl⟩ := freeQueue_keeps H'' g.addr
    refine ⟨c.trans k1.ctx, ar.trans k1.areas, rg.trans k1.regions, fun b hb => ?_,
      fun x hx => k1.metas x (me ▸ hx), fun s hs => k1.slots s (sl ▸ hs)⟩
    rcases ad b hb with h | h
    · exact k1.addrs b h
    · subst h; exact List.mem_append_left _ (List.mem_map_of_mem hg)

/-- The released meta is gone from the result of the release's first stage and from everything
the recursive call makes of it. -/
theorem notin_release {H : HeapState} (hl : HeapLayout E H) {g : Meta} (hg : g ∈ H.metas) :
    g.addr ∉ (dropMeta (unring H g) g).metaAddrs ++ (dropMeta (unring H g) g).freeAddrs := by
  intro hm
  rcases List.mem_append.1 hm with h | h
  · obtain ⟨x, hx, hxa⟩ := List.mem_map.1 h
    have := (List.mem_filter.1 hx).2
    simp [hxa] at this
  · have hf : g.addr ∈ H.freeAddrs := by
      have : (dropMeta (unring H g) g).freeAddrs = H.freeAddrs := by
        unfold HeapState.freeAddrs dropMeta; rw [(unring_parts H g).2.2.1]
      rwa [this] at h
    exact (List.nodup_append.1 hl.metasNodup).2.2 _ (List.mem_map_of_mem hg) _ hf rfl

theorem issued_keeps {H H' : HeapState} (hk : NtfKeeps H H') {a : BitVec 64} (h : H.Issued a) :
    H'.Issued a := by
  unfold HeapState.Issued HeapState.tail at *; rw [hk.ctx, hk.areas]; exact h

/-- **Every outcome of `nontrivial_free` keeps `HeapLayout`.** -/
theorem NtfRel.layout {H : HeapState} {g : Meta} {idx : Nat} {H' : HeapState}
    {mi : BitVec 64 × BitVec 64} (hl : HeapLayout E H) (h : NtfRel H g idx H' mi) :
    HeapLayout E H' := by
  induction h with
  | orOnly => exact hl.updMetas (orMeta_shape _ _)
  | requeue =>
    unfold queueState
    exact ((hl.setRing _ _).updMetas (queueMeta_shape _ _ _)).updMetas (orMeta_shape _ _)
  | @releaseMapped H g idx hg hall hmap =>
    have k1 := (NtfKeeps.unring H g).trans (NtfKeeps.dropMeta (unring H g) g)
    exact ((hl.unringed g).dropped g).queueFree
      (issued_keeps k1 (hl.issued g.addr (List.mem_append_left _ (List.mem_map_of_mem hg))))
      (notin_release hl hg)
  | @releaseNested H g idx H'' mi hg hall hmap s hs hocc p hp hpo hrec ih =>
    have hl1 := (hl.unringed g).dropped g
    have k1 := (NtfKeeps.unring H g).trans (NtfKeeps.dropMeta (unring H g) g)
    have k2 := hrec.keeps
    exact (ih hl1).queueFree
      (issued_keeps (k1.trans k2) (hl.issued g.addr (List.mem_append_left _ (List.mem_map_of_mem hg))))
      (fun hm => notin_release hl hg (k2.addrs _ hm))

end ProvableZdr.Mallocng
