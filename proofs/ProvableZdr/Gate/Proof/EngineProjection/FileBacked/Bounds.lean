import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Space
import LinuxUserProofs.VM.FileWriteLaunch
import LinuxUserProofs.VM.Launch

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A file VMA occupies a subrange of the checkpoint. The anonymous stack
is the only kind of VMA that can grow down in this engine. -/
def RegionBound (r : AddressSpace.Region) : Prop :=
  ∀ p, r.kind.filePage? = some p →
    p.file = soloPorts.model ∧ r.growsDown = false ∧ p.index + r.pageCount ≤ BackingStore.pageCount Llama2c.ckptLen

def RegionBounds (sp : AddressSpace) : Prop :=
  ∀ (k : Nat) r, sp.regions[k]? = some r → RegionBound r

theorem advance_file {kind : AddressSpace.BackingKind} {off : Nat} {p : AddressSpace.FilePage}
    (found : (kind.advance off).filePage? = some p) :
    ∃ base, kind.filePage? = some base ∧ p.file = base.file ∧ p.index = base.index + off := by
  cases kind <;> simp_all [AddressSpace.BackingKind.advance,AddressSpace.BackingKind.filePage?]
  all_goals cases found; exact ⟨rfl,rfl⟩

theorem RegionBound.slice {r} (h : RegionBound r) (off count : Nat) (within : off + count ≤ r.pageCount) :
    RegionBound (r.slice off count) := by
  intro p hit
  obtain ⟨base,kind,file,idx⟩ := advance_file hit
  obtain ⟨model,down,last⟩ := h base kind
  exact ⟨file.trans model,down,show p.index + count ≤ _ by omega⟩

theorem RegionBound.outside {r} (h : RegionBound r) {first start count key rest}
    (member : (key,rest) ∈ r.outside first start count) : RegionBound rest := by
  by_cases far : first + r.pageCount ≤ start ∨ start + count ≤ first
  · simp [AddressSpace.Region.outside,far] at member
    exact member.2 ▸ h
  · simp [AddressSpace.Region.outside,far] at member
    rcases member with left | right
    · rw [left.2.2]; exact h.slice _ _ (by omega)
    · rw [right.2.2]; exact h.slice _ _ (by omega)

theorem RegionBounds.unmap {sp} (prior : RegionBounds sp) (start count : Nat) :
    RegionBounds (sp.unmapPages start count) := by
  intro k r atKey
  by_cases zero : count = 0
  · exact prior k r (by simpa [AddressSpace.unmapPages,zero] using atKey)
  · simp only [AddressSpace.unmapPages,beq_iff_eq,zero,ite_false] at atKey
    rcases VM.getElem?_foldl_insert _ _ atKey with member | empty
    · obtain ⟨⟨first,old⟩,atOld,part⟩ := List.mem_flatMap.mp member
      exact (prior first old (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp atOld)).outside part
    · simp at empty

theorem RegionBounds.mapRegion {sp} (prior : RegionBounds sp) (start : Nat)
    (r : AddressSpace.Region) (pages : Nat → AddressSpace.Page) (within : RegionBound r) :
    RegionBounds (sp.mapRegion start r pages) := by
  intro k next atKey
  by_cases zero : r.pageCount = 0
  · exact prior k next (by simpa [AddressSpace.mapRegion,zero] using atKey)
  · simp only [AddressSpace.mapRegion,beq_iff_eq,zero,ite_false,Std.TreeMap.getElem?_insert] at atKey
    split at atKey
    · cases atKey; exact within
    · exact prior.unmap start r.pageCount k next atKey

theorem RegionBounds.mapping {sp} (h : RegionBounds sp) {v m} (found : sp.mapping? v = some m)
    {p} (file : m.kind.filePage? = some p) :
    p.file = soloPorts.model ∧ p.index < BackingStore.pageCount Llama2c.ckptLen := by
  unfold AddressSpace.mapping? at found
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at found
  obtain ⟨d,_,⟨k,r⟩,atRegion,rfl⟩ := found
  obtain ⟨entry,lo,hi⟩ := LinuxUserProofs.Memory.Regions.region?_eq_some _ _ _ atRegion
  obtain ⟨base,kind,same,idx⟩ := advance_file file
  obtain ⟨model,_,last⟩ := h k r (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp entry) base kind
  exact ⟨same.trans model,by dsimp only at lo hi; omega⟩

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
