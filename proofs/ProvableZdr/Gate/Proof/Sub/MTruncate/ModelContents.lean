import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.Inode

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Extra.KernelStop.IoFrames

/-- Inode 7 is absent or backed by modelled pages. The size of an opaque file
alone would not give PID 1's mapping invariant. -/
def ModelContents (fs : FileSystem) : Prop :=
  fs.contents.get? 7 = none ∨ ∃ size pages, fs.contents.get? 7 = some (.known size pages)

namespace ModelContents

theorem of_row {fs u : FileSystem} (old : ModelContents fs)
    (row : u.contents.get? 7 = fs.contents.get? 7) : ModelContents u := by
  unfold ModelContents at *
  rwa [row]

theorem set_known {fs : FileSystem} (old : ModelContents fs) (file size pages) :
    ModelContents (fs.setContents file (.known size pages)) := by
  by_cases same : file = 7
  · subst file
    exact .inr ⟨size, pages, by simp [FileSystem.setContents, Std.TreeMap.get?_eq_getElem?]⟩
  · exact old.of_row ((Inode.setContents fs file _ 7 (Ne.symm same)).2)

theorem fill {k : KernelData} (old : ModelContents k.fileSystem) (file : FileId) (indices : List Nat) :
    ModelContents (k.fillHoles file indices).fileSystem := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun u : KernelData => ModelContents u.fileSystem) _ _ old
  intro u prior i _
  split <;> try exact prior
  split <;> first | exact prior | apply prior.set_known

theorem sync {k : KernelData} (old : ModelContents k.fileSystem) (file : FileId) :
    ModelContents (k.syncFile file).fileSystem := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact old
  · split <;> exact old.fill file _

theorem write {k : KernelData} (old : ModelContents k.fileSystem) (file pos bytes) :
    ModelContents (k.writeFile file pos bytes).fileSystem := by
  by_cases same : file = 7
  · subst file
    obtain absent | ⟨n, ps, captured⟩ := old
    · simp only [KernelData.writeFile, absent, ite_self]
      exact .inl absent
    · unfold KernelData.writeFile
      rw [captured]
      split
      · exact .inr ⟨n, ps, captured⟩
      · apply sync
        exact set_known (.inr ⟨n, ps, captured⟩ : ModelContents k.fileSystem) _ _ _
  · exact old.of_row ((Inode.write k file pos bytes 7 (Ne.symm same)).2)

theorem truncate {k : KernelData} (old : ModelContents k.fileSystem) (file : FileId) :
    ModelContents (k.truncateFileContents file 0).fileSystem := by
  by_cases same : file = 7
  · subst file
    obtain absent | ⟨n, ps, captured⟩ := old
    · simp only [KernelData.truncateFileContents, absent]
      exact .inl absent
    · unfold KernelData.truncateFileContents
      rw [captured]
      simp only [FileContents.truncate]
      split <;> dsimp only <;> apply sync <;>
        exact set_known (.inr ⟨n, ps, captured⟩ : ModelContents k.fileSystem) _ _ _
  · exact old.of_row ((Inode.truncateContents k file 0 7 (Ne.symm same)).2)

end ModelContents
end ProvableZdr.Gate.Proof.Sub.MTruncate
