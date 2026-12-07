import ProvableZdr.Mallocng.AllocSlot.Activate
import ProvableZdr.Mallocng.NtfWF

/-! Activating the head of a size-class ring preserves the whole heap invariant. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86Proofs LinuxUser LinuxUserProofs ProvableZdr.Llama2c
open X86Proofs.CFG X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img

private theorem activated_fields (g : Meta) {f : Field} (hf : f ∈ HeapState.metaFieldsOf (activateMeta g.addr g)) :
    f ∈ HeapState.metaFieldsOf g ∨ (f.width = 4 ∧ ∃ old ∈ HeapState.metaFieldsOf g, old.range = f.range) := by
  rw [activateMeta_self] at hf
  simp only [HeapState.metaFieldsOf, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (right; refine ⟨rfl, ⟨g.addr + 24, 4, g.avail.setWidth 64⟩, ?_, rfl⟩; simp [HeapState.metaFieldsOf])
    | (right; refine ⟨rfl, ⟨g.addr + 28, 4, g.freed.setWidth 64⟩, ?_, rfl⟩; simp [HeapState.metaFieldsOf])
    | (left; simp [HeapState.metaFieldsOf])

theorem activateHead_wf {E H g} (wf : HeapWF E H) (hg : g ∈ H.metas) {rest}
    (head : H.rings g.sc = g.addr :: rest) : HeapWF E (H.updMetas (activateMeta g.addr)) := by
  let φ := activateMeta g.addr
  have shape := activateMeta_shape g.addr
  have L := wf.layout.updMetas shape
  have atHead : g.addr ∈ H.rings g.sc := by rw [head]; exact List.mem_cons_self
  have cls := (wf.ringClass _ _ atHead).1
  have links (x : Meta) : (φ x).prev = x.prev ∧ (φ x).next = x.next := by
    unfold φ activateMeta; split <;> exact ⟨rfl, rfl⟩
  have fields {f : Field} (hf : f ∈ (H.updMetas φ).fields) :
      f ∈ H.fields ∨ (f.width = 4 ∧ ∃ old ∈ H.fields, old.range = f.range) := by
    have idOn : ∀ x, x.addr ∉ [g.addr] → φ x = x := fun x hx => by
      simp [φ, activateMeta, show x.addr ≠ g.addr by simpa using hx]
    rcases HeapState.mem_fields_updMetas shape idOn (wf.layout.meta_not_free hg) hf with h | h | ⟨x, hx, ha, h⟩
    · exact Or.inl (HeapState.fieldsWithout_sub h)
    · exact Or.inl (HeapState.ctx_mem_fields h)
    · have eq := wf.layout.meta_unique hg hx (List.mem_singleton.mp ha)
      subst x
      rcases activated_fields g h with old | ⟨w, old, held, range⟩
      · exact Or.inl (HeapState.mem_fields_meta hg old)
      · exact Or.inr ⟨w, old, HeapState.mem_fields_meta hg held, range⟩
  refine ⟨wf.init, fun h0 => absurd ((wf.empty h0).2.1 ▸ hg) List.not_mem_nil, L.areaAligned,
    L.areaRegion, wf.areasNodup, L.issued, L.metasNodup, wf.availCount, wf.availMeta, ?_, wf.boundsMap φ (fun x => (shape x).word),
    wf.reuseMap φ (fun x _ safe => activateMeta_reuseSafe _ x safe),
    fun _ hx => groupOk_upd shape wf hx, ?_, wf.slotKeys, ringClass_upd shape wf, ?_, wf.freeLinked,
    wf.ringsNodup, ?_, ringPartial_upd shape wf, ?_, wf.reserve, wf.reserveAligned, wf.brkOk,
    L.regionsDisjoint, L.regionsLow, L.regionsForeign, wf.regionsCode, L.regionsCtx, ?_, wf.allocsGroup,
    L.groupZone, ?_, L.staticApart, wf.regionsPos, wf.regionsAboveZero, wf.regionsBelowTaskSize⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    by_cases he : x.addr = g.addr
    · rw [← he]
      obtain ⟨last, cls', free, masks, big⟩ := wf.metaOk x hx
      have hs := activateMeta_shape x.addr x
      exact ⟨hs.lastIdx ▸ last, hs.sc ▸ cls', hs.freeable ▸ free, MasksOk.activate masks,
        by rw [hs.sc, hs.lastIdx, hs.maplen]; exact big⟩
    · simpa [activateMeta, he] using wf.metaOk x hx
  · intro s hs
    obtain ⟨x, hx, owner, geom⟩ := wf.slotOk s hs
    refine ⟨φ x, List.mem_map_of_mem hx, (shape x).addr.trans owner, ?_⟩
    by_cases he : x.addr = g.addr
    · refine geom.congr (shape x) ?_ ?_ <;> simp [φ, activateMeta, he, geom.freedClear]
    · simpa [φ, activateMeta, he] using geom
  · intro sc i hi
    obtain ⟨x, hx, a, p, n⟩ := wf.ringLinked sc i hi
    exact ⟨φ x, List.mem_map_of_mem hx, (shape x).addr.trans a, (links x).1.trans p, (links x).2.trans n⟩
  · intro sc a ha y hy eq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have xa := (shape x).addr.symm.trans eq
    have ne : x.addr ≠ g.addr := by
      intro same
      have mem : g.addr ∈ H.rings sc := same ▸ xa ▸ List.mem_of_mem_tail ha
      have scEq := wf.ring_sc hg mem
      subst sc
      have unique := wf.rings_nodup cls
      change a ∈ (H.rings g.sc).tail at ha
      rw [head] at unique ha
      exact (List.nodup_cons.mp unique).1 (same ▸ xa ▸ ha)
    simpa [activateMeta, ne] using wf.ringTail sc a ha x hx xa
  · intro y hy off
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have outside : x.addr ∉ H.ringed := by rwa [← (shape x).addr]
    have ne : x.addr ≠ g.addr := fun he => outside (he ▸ mem_ringed cls atHead)
    simpa [activateMeta, ne] using wf.offRing x hx outside
  · intro a ha f hf
    rcases fields hf with old | ⟨_, old, hold, range⟩
    · exact wf.allocsApart a ha f old
    · rw [← range]; exact wf.allocsApart a ha old hold
  · intro y hy f hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    rw [(shape x).group, (shape x).addr]
    rcases fields hf with old | ⟨width, old, hold, range⟩
    · exact wf.headerExcl x hx f old
    · rcases wf.headerExcl x hx old hold with rfl | apart
      · have sizes := congrArg Prod.snd range
        change 8 = f.width at sizes; omega
      · exact Or.inr (range ▸ apart)

theorem activation_run_inv {E H g} (entry : ActivationEntry) (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (inv : HeapInv E m H) (inj : AllInjective m) (hg : g ∈ H.metas) {rest} (head : H.rings g.sc = g.addr :: rest)
    (codeEq : E.code = code) (owner : entry.owner v = g.addr) (empty : g.avail = 0)
    (ok : g.freed &&& actMask g ≠ 0) :
    ∃ w, StepsLe image 100 (entry.thread v m s) (blk 29 Fn.alloc_slot.b29 w (activationMem m g) s) ∧
      HeapInv E (activationMem m g) (H.updMetas (activateMeta g.addr)) ∧ AllInjective (activationMem m g) ∧
      word w 6 = g.addr ∧ word w 0 = (g.freed &&& actMask g).setWidth 64 ∧ ActivationKeeps v w := by
  obtain ⟨w, steps, memory, owner', result, kept⟩ := activation_run entry v m s inv.1.layout inv.2.1 inj hg codeEq owner empty ok
  have write₁ := KeptBytes.store m (g.addr + 28) (g.freed &&& ~~~actMask g)
  have write₂ := KeptBytes.store (memStore m (g.addr + 28) (g.freed &&& ~~~actMask g)) (g.addr + 24) (g.freed &&& actMask g)
  exact ⟨w, steps, ⟨activateHead_wf inv.1 hg head, memory,
    ((inv.2.2.of_kept write₁).of_kept write₂).congr rfl rfl rfl rfl⟩,
    AllInjective.of_space write₂.space (AllInjective.of_space write₁.space inj), owner', result, kept⟩

end ProvableZdr.Mallocng.AllocSlot
