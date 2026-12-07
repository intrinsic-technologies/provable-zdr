import ProvableZdr.Gate.Proof.Machine.KernelFrame.Duplicate
import ProvableZdr.Gate.Contracts.Attempt.Private

namespace ProvableZdr.Gate.Proof.Sub.KfFields.TailAliases
open LinuxUser LinuxUserProofs KernelFrame.ForkCopy

/-- If the child still names a physical page below the original allocator
cursor, duplication left the original PTE at that virtual page. -/
private theorem duplicate_old_entry {sp : AddressSpace} {q pb : Nat} {d : AddressSpace.Page}
    (xs : List (Nat × AddressSpace.Page)) (acc : AddressSpace × BackingStore)
    (low : pb < acc.2.nextPage) (back : d.backing = some pb)
    (hit : ((xs.foldl (dupEntry sp) acc).1.pages[q]?) = some d) : acc.1.pages[q]? = some d := by
  induction xs generalizing acc with
  | nil => exact hit
  | cons x xs ih =>
    have effect := dupEntry_spec sp acc x
    have old := ih _ (Nat.lt_of_lt_of_le low effect.1) hit
    rcases effect.2.2 with same | inserted
    · simpa only [same] using old
    · rw [inserted,Std.TreeMap.getElem?_insert] at old
      split at old
      · cases old
        exact (Nat.ne_of_lt low (Option.some.inj back).symm).elim
      · exact old

/-- A surviving alias of an already allocated file cache page has exactly the
parent's mapping. Fork changes the VMA lock bit, which mappingAt? does not observe. -/
theorem fork_cache_origin {sp : AddressSpace} {store : BackingStore} {addr m pb}
    (low : pb < store.nextPage) (atChild : (sp.duplicate store).1.mappingAt? addr = some m)
    (back : m.backing = some pb) : sp.mappingAt? addr = some m := by
  let page := addr / BackingStore.pageSize
  unfold AddressSpace.mappingAt? AddressSpace.mapping? at atChild
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at atChild
  obtain ⟨d,found,⟨start,r⟩,region,rfl⟩ := atChild
  have parentPage : sp.pages[page]? = some d := by
    let initial : AddressSpace × BackingStore :=
      ({sp with regions := sp.regions.map (fun _ r => {r with locked := false})},store)
    apply duplicate_old_entry (sp := sp) sp.pages.toList initial low (show d.backing = some pb from back)
    unfold AddressSpace.duplicate at found
    rw [Std.TreeMap.foldl_eq_foldl_toList] at found
    exact found
  rw [(privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.Duplicate
    ProvableZdr.Gate.Proof.KernelFrame.ForkCopy.duplicate_region)] at region
  obtain ⟨⟨first,prior⟩,before,eq⟩ := Option.map_eq_some_iff.mp region
  cases eq
  change (do
    let d ← sp.pages[page]?
    let (f,v) ← sp.region? page
    pure (v.mapping (page-f) d)) = _
  change sp.region? page = _ at before
  simp only [parentPage,before,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  rfl

end ProvableZdr.Gate.Proof.Sub.KfFields.TailAliases
