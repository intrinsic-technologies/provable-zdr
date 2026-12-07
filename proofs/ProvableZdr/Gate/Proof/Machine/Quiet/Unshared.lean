import ProvableZdr.Gate.Proof.Machine.Quiet.Footprint
import LinuxUserProofs.VM.LoadImage
import LinuxUserProofs.Memory.AddressSpace

/-! # No region maps a file shared

The `unshared` clause of `FilePagesSealed`: mapping a region whose kind maps no file shared keeps
it, and every mapping and stack growth reads its kind from a region, advanced. -/

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A kind that maps no file shared. -/
abbrev NotShared (kind : AddressSpace.BackingKind) : Prop := ∀ page w, kind ≠ .sharedFile page w

/-- No region of a space maps a file shared. -/
abbrev RegionsUnshared (sp : AddressSpace) : Prop := ∀ e ∈ sp.regions.toList, NotShared e.2.kind

theorem NotShared.advance {kind : AddressSpace.BackingKind} (h : NotShared kind) (n : Nat) :
    NotShared (kind.advance n) := by
  intro page w eq
  cases kind <;> simp only [AddressSpace.BackingKind.advance] at eq <;>
    first | exact h _ _ rfl | cases eq

/-- The pieces of a region outside an unmapped range are slices of it. -/
theorem outside_unshared {region : AddressSpace.Region} (h : NotShared region.kind)
    {first start count : Nat} {piece : Nat × AddressSpace.Region}
    (mem : piece ∈ region.outside first start count) : NotShared piece.2.kind := by
  unfold AddressSpace.Region.outside at mem
  dsimp only at mem
  split at mem
  · simp only [List.mem_singleton] at mem; subst mem; exact h
  · simp only [List.mem_append] at mem
    rcases mem with left | right
    · split at left
      · simp only [List.mem_singleton] at left; subst left; exact h.advance _
      · simp at left
    · split at right
      · simp only [List.mem_singleton] at right; subst right; exact h.advance _
      · simp at right

theorem RegionsUnshared.mapRegion {sp : AddressSpace} (h : RegionsUnshared sp)
    (positive : ∀ e ∈ sp.regions.toList, 0 < e.2.pageCount)
    (ordered : sp.regions.toList.Pairwise (fun l r => l.1 + l.2.pageCount ≤ r.1))
    (start : Nat) (region : AddressSpace.Region) (pageAt : Nat → AddressSpace.Page)
    (kind : NotShared region.kind) : RegionsUnshared (sp.mapRegion start region pageAt) := by
  unfold AddressSpace.mapRegion
  split
  · exact h
  · rename_i nonzero
    have count : 0 < region.pageCount := by simp at nonzero; omega
    intro e member
    rcases (LinuxUserProofs.Memory.Regions.insert_regions_member _ _ _ e).mp member with
      same | ⟨_, old⟩
    · subst same; exact kind
    · obtain ⟨original, mem, piece⟩ :=
        (LinuxUserProofs.Memory.Regions.unmapPages_regions_member sp start region.pageCount
          count positive ordered e).mp old
      exact outside_unshared (h original mem) piece

/-- A page's mapping takes its kind from the region that holds the page. -/
theorem FilePagesSealed.space_mapping_unshared {k : KernelData} (sealed : FilePagesSealed k)
    {id : AddressSpaceId} {sp : AddressSpace} (found : k.space? id = some sp) {page : Nat}
    {m : AddressSpace.Mapping} (hit : sp.mapping? page = some m) : NotShared m.kind := by
  unfold AddressSpace.mapping? at hit
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hit
  obtain ⟨data, _, ⟨start, region⟩, selected, rfl⟩ := hit
  obtain ⟨member, _, _⟩ := LinuxUserProofs.Memory.Regions.region?_eq_some sp page _ selected
  exact NotShared.advance (sealed.unshared id sp found _ member) _

theorem FilePagesSealed.mapping_unshared {k : KernelData} (sealed : FilePagesSealed k)
    {id : AddressSpaceId} {addr : Nat} {m : AddressSpace.Mapping}
    (hit : k.mappingAt? id addr = some m) : NotShared m.kind := by
  unfold KernelData.mappingAt? at hit
  cases found : k.space? id with
  | none => simp [found] at hit
  | some sp =>
    rw [found, Option.bind_some] at hit
    exact sealed.space_mapping_unshared found hit

/-- A stack grows with the kind of the stack region above the fault. -/
theorem FilePagesSealed.outcome_unshared {k : KernelData} (sealed : FilePagesSealed k)
    {id : AddressSpaceId} {limits : ResourceLimits} {addr start count : Nat}
    {perm : AddressSpace.Permissions} {kind : AddressSpace.BackingKind}
    (out : StackGrowth.outcome k id limits addr = .grows start count perm kind) : NotShared kind := by
  unfold StackGrowth.outcome at out
  cases found : k.space? id with
  | none => simp [found] at out
  | some sp =>
    rw [found] at out
    dsimp only at out
    split at out <;> try cases out
    cases gt : sp.mappings.getEntryGT? (addr / BackingStore.pageSize) with
    | none => simp [gt] at out
    | some pair =>
      rcases pair with ⟨stackStart, stack⟩
      simp only [gt] at out
      split at out <;> try cases out
      split at out <;> try cases out
      obtain ⟨at_, _, _⟩ := (VM.entryGT_iff sp.mappings _ stackStart stack).mp gt
      rw [LinuxUserProofs.Memory.getElem?_mappings] at at_
      exact sealed.space_mapping_unshared found at_

theorem FilePagesSealed.accessOutcome_unshared {k : KernelData} (sealed : FilePagesSealed k)
    {id : AddressSpaceId} {limits : ResourceLimits} {access : AddressSpace.Access}
    {address length start count : Nat} {perm : AddressSpace.Permissions}
    {kind : AddressSpace.BackingKind}
    (out : StackGrowth.accessOutcome k id limits access address length = .grows start count perm kind) :
    NotShared kind := by
  unfold StackGrowth.accessOutcome at out
  cases found : k.space? id with
  | none => simp [found] at out
  | some sp =>
    rw [found] at out
    dsimp only at out
    split at out
    · exact sealed.outcome_unshared out
    · cases out

end ProvableZdr.Gate.Proof.Quiet
