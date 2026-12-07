import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Kernel
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Growth

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.KfFields.SpaceValid

theorem RegionBounds.down {sp} (h : RegionBounds sp) {v m} (hit : sp.mapping? v = some m)
    (down : m.growsDown = true) : m.kind.filePage? = none := by
  cases hf : m.kind.filePage? with
  | none => rfl
  | some page =>
    unfold AddressSpace.mapping? at hit
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨d,_,⟨k,r⟩,region,rfl⟩ := hit
    obtain ⟨entry,_,_⟩ := LinuxUserProofs.Memory.Regions.region?_eq_some _ _ _ region
    obtain ⟨p,kind,_,_⟩ := advance_file hf
    have off := (h k r (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp entry) p kind).2.1
    change r.growsDown = true at down
    rw [off] at down
    contradiction

theorem KernelLayout.outcome {k} (old : KernelLayout k) {id lim addr start count perm kind}
    (out : StackGrowth.outcome k id lim addr = .grows start count perm kind) : kind.filePage? = none := by
  unfold StackGrowth.outcome at out
  split at out <;> try contradiction
  rename_i sp found
  try dsimp only at out
  split at out <;> try contradiction
  split at out <;> try contradiction
  rename_i top m above
  try dsimp only at out
  cases down : m.growsDown with
  | false => simp [down] at out
  | true =>
    simp only [down,Bool.not_true,Bool.false_eq_true,ite_false] at out
    split at out <;> try contradiction
    cases out
    obtain ⟨lookup,_,_⟩ := (VM.entryGT_iff _ _ _ _).mp above
    rw [LinuxUserProofs.Memory.getElem?_mappings] at lookup
    exact (old.2 _ _ found).bounds.down lookup down

theorem KernelLayout.grow {k} (old : KernelLayout k) (id start count perm kind)
    (anon : AddressSpace.BackingKind.filePage? kind = none) :
    KernelLayout (StackGrowth.grow k id start count perm kind) := by
  have valid := old.valid.grow id start count perm kind
  unfold StackGrowth.grow at valid ⊢
  split <;> rename_i test
  · exact old
  · have pos : count ≠ 0 := by simpa using test
    rw [ite_eq_right test] at valid
    apply (old.fresh id start count perm kind true anon).modify
    intro sp row facts
    have good := valid id _ (by rw [SpacesValid.space?_modifySpace,ite_eq_left rfl,row]; rfl)
    refine ⟨good,?_,?_⟩
    · intro key r atKey
      split at atKey <;> try exact facts.bounds key r atKey
      rename_i added prev addedRow prevRow
      dsimp only at atKey
      split at atKey <;> try exact facts.bounds key r atKey
      change ((sp.regions.erase (start+count)).insert start _)[key]? = some r at atKey
      rw [Std.TreeMap.getElem?_insert] at atKey
      split at atKey
      · cases atKey
        unfold KernelData.mapFreshPages KernelData.allocateZeroed KernelData.allocate at row
        rw [SpacesValid.space?_modifySpace,ite_eq_left rfl] at row
        obtain ⟨before,_,rfl⟩ := Option.map_eq_some_iff.mp row
        unfold AddressSpace.mapPages AddressSpace.mapRegion at addedRow
        rw [ite_eq_right (by simpa using pos)] at addedRow
        dsimp only at addedRow
        rw [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert_self] at addedRow
        cases addedRow
        intro p file
        change kind.filePage? = some p at file
        simp [anon] at file
      · rw [Std.TreeMap.getElem?_erase] at atKey
        split at atKey <;> first | contradiction | exact facts.bounds key r atKey
    · split <;> try exact facts.resident
      dsimp only
      split <;> exact facts.resident

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
