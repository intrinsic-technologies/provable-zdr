import ProvableZdr.Llama2c.ReadCheckpoint.ReopenDescriptor

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 LinuxUser LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Musl.Stdio

/-- Each byte the old copy could reach has a mapping with a backing page,
even when a later backing store has a different allocation cursor. -/
private theorem prefixMapping (sp : AddressSpace) (b : BackingStore) (a n : Nat)
    {x : Nat} (inside : x < a + sp.accessiblePrefix b .read a n) (start : a ≤ x) :
    ∃ mp page, sp.mappingAt? x = some mp ∧ mp.backing = some page := by
  have go (pages last : Nat) (lo : last ≤ x)
      (hi : x < AddressSpace.accessiblePrefix.go sp b .read a n last pages) :
      ∃ mp page, sp.mappingAt? x = some mp ∧ mp.backing = some page := by
    induction pages generalizing last with
    | zero => change x < last at hi; omega
    | succ pages ih =>
      rw [AddressSpace.accessiblePrefix.go] at hi
      cases found : sp.mapping? (last / BackingStore.pageSize) with
      | none => simp [found] at hi; omega
      | some mp =>
        simp only [found] at hi
        split at hi
        · rename_i ok
          let stop := (last / BackingStore.pageSize + 1) * BackingStore.pageSize
          by_cases next : min (a+n) stop ≤ x
          · exact ih _ next hi
          · have pageEq : x / BackingStore.pageSize = last / BackingStore.pageSize := by
              dsimp [stop, BackingStore.pageSize] at next ⊢; omega
            obtain ⟨page,backed,_⟩ := (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp ok).2
            exact ⟨mp,page,by simpa only [AddressSpace.mappingAt?,pageEq] using found,backed⟩
        · omega
  unfold AddressSpace.accessiblePrefix at inside
  split at inside
  · omega
  · apply go (BackingStore.pagesSpanned a n) a start
    omega

/-- A mapped pathname word rules out both access gaps for any backing.
On a short copy the first inaccessible byte is already in a backed mapping. -/
private theorem pathWordAccess {sp : AddressSpace} {p : BitVec 64} {old : BackingStore}
    (full : sp.accessiblePrefix old .read p.toNat 8 = 8)
    {k : KernelData} (selected : k.currentSpace? = some sp) : AccessOk k .read p.toNat 8 := by
  intro t ht
  have hs : k.space? t.space = some sp := by simpa [KernelData.currentSpace?,ht] using selected
  let reached := sp.accessiblePrefix k.backing .read p.toNat 8
  by_cases short : reached < 8
  · obtain ⟨mp,page,mapping,backed⟩ := prefixMapping sp old p.toNat 8
      (x := p.toNat+reached) (by rw [full]; omega) (Nat.le_add_right ..)
    have noPast : k.pastEndMayBeMapped mp = false := by
      simp [KernelData.pastEndMayBeMapped,AddressSpace.Mapping.pastEnd,backed]
    have inMap : sp.mappings.contains ((p.toNat+reached)/BackingStore.pageSize) = true := by
      rw [Std.TreeMap.contains_eq_isSome_getElem?,LinuxUserProofs.Memory.getElem?_mappings]
      change (sp.mappingAt? _).isSome = true
      rw [mapping]; rfl
    dsimp only [reached] at mapping inMap short
    refine ⟨?_,?_⟩
    · simp [KernelData.pastEndStop?,hs,short,mapping,noPast,guard]
    · intro other eq
      cases hs.symm.trans eq
      right
      intro start count perms kind grew
      simp [StackGrowth.accessOutcome,StackGrowth.outcome,hs,short,inMap] at grew
  · dsimp only [reached] at short
    refine ⟨by simp [KernelData.pastEndStop?,hs,short,guard],?_⟩
    intro other eq
    cases hs.symm.trans eq
    right
    intro start count perms kind grew
    simp [StackGrowth.accessOutcome,hs,short] at grew

/-- Permission to copy the existing release pathname at the wrapper's
current backing. The NUL at offset two selects an eight-byte access. -/
theorem PathBytes.openAccess {sp p old} {k : KernelData} (bytes : PathBytes sp k.backing p false)
    (selected : k.currentSpace? = some sp) (full : sp.accessiblePrefix old .read p.toNat 8 = 8)
    (mode : BitVec 64) : Musl.OpenPathAccess k sp (OpenLookup.readOnlyRequest p mode) := by
  intro _ _
  have valid (i : Nat) (hi : i<8) : AddressSpace.isUserAddress (p.toNat+i)=true := by
    have := bytes.low; apply decide_eq_true; omega
  have zero := valid 0 (by decide)
  simp only [Nat.add_zero] at zero
  have nul : (sp.readPrefix k.backing .read p.toNat 4096).bytes.idxOf? 0=some 2 := by
    rw [AddressSpace.readPrefix,ite_eq_right (by simp [zero]),bytes.slash]
    rw [AddressSpace.readPrefix,ite_eq_right (by simp [valid 1 (by decide)]),bytes.name]
    rw [AddressSpace.readPrefix,show p.toNat+1+1=p.toNat+2 by omega,bytes.nul]
    simp only [valid 2 (by decide),Bool.not_true,Bool.false_eq_true,↓reduceIte]
    rfl
  change (match (sp.readPrefix k.backing .read p.toNat 4096).bytes.idxOf? 0 with
    | none => _ | some n => _)
  rw [nul]
  exact fun _ => pathWordAccess full selected

end ProvableZdr.Llama2c.ReadCheckpoint
