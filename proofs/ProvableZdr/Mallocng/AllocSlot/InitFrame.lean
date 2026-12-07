import ProvableZdr.Mallocng.AllocSlot.ConsGroup

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective NumDisjoint KeptBytes Range)

/-- The sequence of usage counters and the mmap counter both occupy unpinned
parts of the allocator context. -/
theorem initContext_apart {E H} (hl : HeapLayout E H) {w : Range} (sc : Nat) (cls : sc<48)
    (site : w=(usageAddr sc,8) ∨ w=(ctxAddr+12,4)) :
    Within w (ctxAddr,ctxSize) ∧ ∀ f∈H.fields,NumDisjoint f.range w := by
  have U : (usageAddr sc).toNat=ctxAddr.toNat+464+8*sc := by
    rw [usageAddr,toNat_add_small (by rw [ctxAddr_toNat]; omega)]; omega
  have C : (ctxAddr+12).toNat=ctxAddr.toNat+12 := rfl
  have win : Within w (ctxAddr,ctxSize) := by
    rcases site with rfl|rfl <;> simp only [Within,ctxSize] <;> omega
  refine ⟨win,?_⟩
  intro f hf
  rcases HeapState.fields_cases hf with ctx|other
  · have key (off width : Nat) (v : BitVec 64) (bounded : off+width≤ctxSize)
        (counterGap : off+width≤12 ∨ 16≤off) (usageGap : off+width≤464 ∨ 848≤off) :
        NumDisjoint (HeapState.ctxField off width v).range w := by
      have start : (ctxAddr+BitVec.ofNat 64 off).toNat=ctxAddr.toNat+off :=
        toNat_add_small (by rw [ctxAddr_toNat]; unfold ctxSize at bounded; omega)
      rcases site with rfl|rfl <;> simp only [HeapState.ctxField,Field.range,NumDisjoint] <;> omega
    unfold HeapState.ctxFields at ctx
    rcases List.mem_append.mp ctx with ctx|h
    · rcases List.mem_append.mp ctx with ctx|h
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at ctx
        rcases ctx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact key _ _ _ (by decide) (by decide) (by decide)
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
        have bound := List.mem_range.mp hi
        exact key _ _ _ (by unfold ctxSize; omega) (by omega) (by omega)
    · obtain rfl := List.mem_singleton.mp h
      exact key _ _ _ (by decide) (by decide) (by decide)
  · exact NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ win (hl.fieldsWithout_ctx other)

/-- The old heap keeps all its fields while the new header and meta are
initialized. Fresh mapped storage or the vacant enclosing slot supplies the
separation of the group header. -/
theorem groupInit_oldMem {E H m g} (wf : HeapWF E H) (mem : HeapMem E m H) (inj : AllInjective m)
    (a : InitArea m g) (cls : g.sc<48) (issued : H.Issued g.addr)
    (fresh : g.addr∉H.metaAddrs++H.freeAddrs)
    (groupApart : ∀ f∈H.fields,NumDisjoint f.range (g.group,9)) :
    HeapMem E (groupInitOutput m g) H := by
  have usage := initContext_apart wf.layout g.sc cls (Or.inl rfl)
  apply mem.frame inj (groupInit_kept m g)
  intro w hw
  rcases initWrites_sites a hw with rfl|metaSite|groupSite
  · exact ⟨Nat.le_trans usage.1.2 mem.ctxRW.1.1,usage.2⟩
  · exact ⟨Nat.le_trans metaSite.2 a.metaR.1,fun f hf =>
      NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ metaSite (wf.layout.unused_apart issued fresh hf)⟩
  · exact ⟨Nat.le_trans groupSite.2 a.groupR.1,fun f hf =>
      NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ groupSite (groupApart f hf)⟩

end ProvableZdr.Mallocng.AllocSlot
