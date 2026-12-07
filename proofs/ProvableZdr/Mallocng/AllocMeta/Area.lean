import ProvableZdr.Mallocng.AllocMeta.Model
import ProvableZdr.Mallocng.NtfWF

/-!
# A new meta area

`alloc_meta`'s paths (iv)–(vi) end in blocks 31 and 33: the area at `p` (a page taken from the
reserve after `mprotect`, or the last page of a `brk` growth) joins the areas as the tail, the
context gets its 101 slots at `p + 24` (`avail_meta_count = 101` before block 15 issues the first),
the reserve becomes `(areas', cnt)` and the break `brk'`. On the abstract heap that is
`linkArea`, with the heap's regions replaced by `regs`: every region but the reserve kept, the
area's page a `metaArea` region, and the new reserve (if any). `HeapWF.linkArea`: the result is well
formed when `regs` is (disjoint, below the user limit, apart from the foreign ranges, the code, the
context and the static fields) and the area's page misses every kept region.
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint AllInjective KeptBytes)

variable {E : HeapEnv} {H : HeapState}

/-- **A new meta area at `p`** (before block 15 issues its first slot). -/
def linkArea (H : HeapState) (p : BitVec 64) (regs : List Region) (cnt : Nat) (areas' brk' : BitVec 64) :
    HeapState :=
  let c₁ : Ctx := { H.ctx with availMetaCount := areaSlots }
  let c₂ : Ctx := { c₁ with availMeta := p + BitVec.ofNat 64 areaHeader }
  let c₃ : Ctx := { c₂ with availMetaAreaCount := cnt }
  let c₄ : Ctx := { c₃ with availMetaAreas := areas' }
  let c₅ : Ctx := { c₄ with brk := brk' }
  let H₁ : HeapState := { H with areas := H.areas ++ [p] }
  let H₂ : HeapState := { H₁ with regions := regs }
  { H₂ with ctx := c₅ }

theorem linkArea_tail (H : HeapState) (p : BitVec 64) (regs : List Region) (cnt : Nat)
    (areas' brk' : BitVec 64) : (linkArea H p regs cnt areas' brk').tail = p := by
  simp [linkArea, HeapState.tail]

/-- A field of the linked heap: a field of `H`, a context field, or the new area's `check`. -/
theorem fields_linkArea {p : BitVec 64} {regs : List Region} {cnt : Nat} {areas' brk' : BitVec 64}
    {f : Field} (hf : f ∈ (linkArea H p regs cnt areas' brk').fields) :
    f ∈ H.fields ∨ f ∈ (linkArea H p regs cnt areas' brk').ctxFields ∨ f = ⟨p, 8, H.ctx.secret⟩ := by
  have toH : ∀ {P : Prop}, (f ∈ H.fields ↔ P) → P → f ∈ H.fields := fun e p => e.2 p
  have eH : f ∈ H.fields ↔ ((((((((f ∈ rodataFields ∨ f ∈ globalFields) ∨ f ∈ H.ctxFields) ∨
      f ∈ H.areaFields) ∨ f ∈ H.metaFields) ∨ f ∈ H.freeMetaFields) ∨ f ∈ H.groupFields) ∨
      f ∈ H.slotFields) ∨ f ∈ H.tailFields) := by
    unfold HeapState.fields; simp only [List.mem_append]
  unfold HeapState.fields at hf
  simp only [List.mem_append] at hf
  rcases hf with (((((((hs | hs) | hc) | har) | hme) | hfr) | hg) | hsl) | ht
  · exact .inl (toH eH (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hs)))))))))
  · exact .inl (toH eH (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hs)))))))))
  · exact .inr (.inl hc)
  · unfold HeapState.areaFields at har
    change f ∈ (H.areas ++ [p]).map (fun A => (⟨A, 8, H.ctx.secret⟩ : Field)) at har
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton] at har
    rcases har with h | h
    · exact .inl (toH eH (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by
        unfold HeapState.areaFields; exact h))))))))
    · exact .inr (.inr h)
  · exact .inl (toH eH (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hme))))))
  · exact .inl (toH eH (Or.inl (Or.inl (Or.inl (Or.inr hfr)))))
  · exact .inl (toH eH (Or.inl (Or.inl (Or.inr hg))))
  · exact .inl (toH eH (Or.inl (Or.inr hsl)))
  · exact .inl (toH eH (Or.inr ht))

/-- **The linked heap is well formed.** -/
theorem HeapWF.linkArea (hwf : HeapWF E H) (h1 : H.ctx.initDone = 1)
    {p : BitVec 64} {regs : List Region} {cnt : Nat} {areas' brk' : BitVec 64}
    (hal : p.toNat % 4096 = 0) {prov : Prov} (hreg : ⟨p, 4096, prov, .metaArea⟩ ∈ regs)
    (hkeep : ∀ r ∈ H.regions, r.kind ≠ .reserve → r ∈ regs)
    (hpOld : ∀ r ∈ H.regions, r.kind ≠ .reserve → NumDisjoint r.range (p, 4096))
    (hres : 0 < cnt → ⟨areas', cnt * 4096, .mmap, .reserve⟩ ∈ regs ∧ areas'.toNat % 4096 = 0)
    (hbrk : brk' = 0 ∨ brk' = BitVec.allOnes 64 ∨ brk'.toNat % 4096 = 0)
    (hdisj : regs.Pairwise fun r r' => NumDisjoint r.range r'.range)
    (hlow : ∀ r ∈ regs, r.base.toNat + r.len ≤ AddressSpace.userAddressLimit)
    (hforeign : ∀ r ∈ regs, ∀ x ∈ E.foreign, NumDisjoint r.range x)
    (hcode : ∀ r ∈ regs, ∀ b ∈ E.code, ¬ (r.base.toNat ≤ b.1.toNat ∧ b.1.toNat < r.base.toNat + r.len))
    (hctx : ∀ r ∈ regs, NumDisjoint r.range (ctxAddr, ctxSize))
    (hstatic : ∀ r ∈ regs, ∀ f ∈ rodataFields ++ globalFields, NumDisjoint r.range f.range)
    (hpos : ∀ r ∈ regs, 0 < r.len)
    (hbase : ∀ r ∈ regs, BackingStore.pageSize ≤ r.base.toNat) :
    HeapWF E (linkArea H p regs cnt areas' brk') := by
  have hl := hwf.layout
  -- `p` is no old area
  have pnot : p ∉ H.areas := by
    intro hp
    obtain ⟨prov₀, hr₀⟩ := hwf.areaRegion p hp
    have := hpOld _ hr₀ (by simp)
    exact numDisjoint_self_false this (show 0 < 4096 by decide)
  -- the regions' disjointness from the new area's
  have area_apart : ∀ r ∈ regs, r ≠ ⟨p, 4096, prov, .metaArea⟩ →
      NumDisjoint r.range (p, 4096) := by
    intro r hr hne
    have := pairwise_of_mem (fun a b h => NumDisjoint.symm h) hdisj hr hreg hne
    exact this
  have group_ne : ∀ r ∈ regs, (∃ o, r.kind = .group o) → r ≠ ⟨p, 4096, prov, .metaArea⟩ := by
    rintro r - ⟨o, ho⟩ rfl; cases ho
  -- the new area's `check` word misses every live allocation and every group header
  have area_alloc : ∀ al ∈ H.allocs, NumDisjoint al (p, 8) := by
    intro al hal
    obtain ⟨r, hr, hk, h1', h2'⟩ := hwf.allocsGroup al hal
    have hr' := hkeep r hr (by obtain ⟨o, ho⟩ := hk; rw [ho]; simp)
    have := area_apart r hr' (group_ne r hr' hk)
    simp only [NumDisjoint, Region.range] at this ⊢; omega
  refine ⟨.inr h1, fun h => absurd (h1.symm.trans h) (by decide), ?_, ?_, ?_, ?_, hwf.metasNodup,
    Nat.le_refl _, ?_, hwf.metaOk, hwf.classBounds, hwf.reuseSafe, ?_, hwf.slotOk, hwf.slotKeys, hwf.ringClass, hwf.ringLinked,
    hwf.freeLinked, hwf.ringsNodup, hwf.ringTail, hwf.ringPartial, hwf.offRing,
    fun h => (hres (by exact h)).1, fun h => (hres (by exact h)).2, hbrk, hdisj, fun r hr => Nat.le_trans (hlow r hr) (by decide), hforeign, hcode, hctx,
    fun al hal f hf => ?_, ?_, ?_, fun g hg f hf => ?_, hstatic, hpos, hbase, hlow⟩
  · -- areaAligned
    intro A hA
    change A ∈ H.areas ++ [p] at hA
    simp only [List.mem_append, List.mem_singleton] at hA
    rcases hA with hA | rfl
    · exact hwf.areaAligned A hA
    · exact hal
  · -- areaRegion
    intro A hA
    change A ∈ H.areas ++ [p] at hA
    simp only [List.mem_append, List.mem_singleton] at hA
    rcases hA with hA | rfl
    · obtain ⟨pv, hr⟩ := hwf.areaRegion A hA
      exact ⟨pv, hkeep _ hr (by simp)⟩
    · exact ⟨prov, hreg⟩
  · -- areasNodup
    show (H.areas ++ [p]).Nodup
    exact List.nodup_append.2 ⟨hwf.areasNodup, by simp, fun a ha b hb => by
      rw [List.mem_singleton] at hb; subst hb; exact fun e => pnot (e ▸ ha)⟩
  · -- issued
    intro a ha
    obtain ⟨A, hA, k, hk, ha', -⟩ := hwf.issued a ha
    refine ⟨A, (show A ∈ H.areas ++ [p] from List.mem_append_left _ hA), k, hk, ha', fun hAt => ?_⟩
    rw [linkArea_tail] at hAt; subst hAt; exact absurd hA pnot
  · -- availMeta
    intro _
    refine ⟨(show H.areas ++ [p] ≠ [] by simp), ?_⟩
    rw [linkArea_tail]; show p + BitVec.ofNat 64 areaHeader = p + BitVec.ofNat 64 (areaHeader + metaBytes * (areaSlots - areaSlots))
    simp
  · -- groupOk
    intro g hg
    obtain ⟨al, hmap, hnest⟩ := hwf.groupOk g hg
    refine ⟨al, fun hm => ?_, hnest⟩
    obtain ⟨⟨pv, hr⟩, rest⟩ := hmap hm
    exact ⟨⟨pv, hkeep _ hr (by simp)⟩, rest⟩
  · -- allocsApart
    rcases fields_linkArea hf with h | h | rfl
    · exact hwf.allocsApart al hal f h
    · obtain ⟨f', hf', hr⟩ := ctxField_range (H := H) h
      rw [← hr]; exact hwf.allocsApart al hal f' (HeapState.ctx_mem_fields hf')
    · exact area_alloc al hal
  · -- allocsGroup
    intro al hal
    obtain ⟨r, hr, hk, rest⟩ := hwf.allocsGroup al hal
    exact ⟨r, hkeep r hr (by obtain ⟨o, ho⟩ := hk; rw [ho]; simp), hk, rest⟩
  · -- groupZone
    intro f hf
    obtain ⟨r, hr, hk, rest⟩ := hwf.groupZone f hf
    exact ⟨r, hkeep r hr (by obtain ⟨o, ho⟩ := hk; rw [ho]; simp), hk, rest⟩
  · -- headerExcl
    rcases fields_linkArea hf with h | h | rfl
    · exact hwf.headerExcl g hg f h
    · right
      obtain ⟨rg, hrg, -, hwg, -⟩ := Ntf.group_region hl hg
      exact NumDisjoint.within (ctxField_within h) hwg (hl.regionsCtx rg hrg).symm
    · right
      obtain ⟨rg, hrg, hk, hwg, -⟩ := Ntf.group_region hl hg
      have hrg' := hkeep rg hrg (by obtain ⟨o, ho⟩ := hk; rw [ho]; simp)
      have := area_apart rg hrg' (group_ne rg hrg' hk)
      obtain ⟨w1, w2⟩ := hwg
      simp only [NumDisjoint, Region.range, Field.range] at this w1 w2 ⊢; omega

end ProvableZdr.Mallocng
