import ProvableZdr.Gate.Proof.Files.History

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser

/-- An existing model inode stays present. If a step first advances the
allocator to 8, that step has installed the metadata of inode 7. -/
structure ModelMetadataStep (a b : FileSystem) : Prop where
  retains : (a.metadata.get? 7).isSome = true → (b.metadata.get? 7).isSome = true
  installs : b.nextFile ≠ a.nextFile → b.nextFile = 8 → (b.metadata.get? 7).isSome = true

theorem ModelMetadataStep.refl (fs : FileSystem) : ModelMetadataStep fs fs :=
  ⟨id,fun different => (different rfl).elim⟩

theorem ModelMetadataStep.trans {a b c : FileSystem} (ab : ModelMetadataStep a b)
    (bc : ModelMetadataStep b c) : ModelMetadataStep a c := by
  refine ⟨fun present => bc.retains (ab.retains present),?_⟩
  intro moved eight
  by_cases same : c.nextFile = b.nextFile
  · exact bc.retains (ab.installs (fun eq => moved (same.trans eq)) (same.symm.trans eight))
  · exact bc.installs same eight

theorem ModelMetadataStep.create (fs : FileSystem) (parent name md id) :
    ModelMetadataStep fs (fs.createRegular parent name md id) := by
  constructor
  · intro known
    change ((fs.metadata.insert id md)[7]?).isSome = true
    rw [Std.TreeMap.getElem?_insert]
    split <;> first | rfl | exact known
  · intro _ eight
    change id + 1 = 8 at eight
    have eq : id = 7 := Nat.succ.inj eight
    subst id
    change ((fs.metadata.insert 7 md)[7]?).isSome = true
    simp

end ProvableZdr.Gate.Proof.Files
