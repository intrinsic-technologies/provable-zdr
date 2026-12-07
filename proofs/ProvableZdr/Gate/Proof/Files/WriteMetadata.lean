import ProvableZdr.Gate.Contracts.Launch.ModelMetadata

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls.Files

/-- The reached gate's model inode is read-only whenever it exists. -/
def modelReadOnly (k : KernelData) : Prop :=
  ∀ md, k.fileSystem.metadata.get? 7 = some md → md.mode = 0o444

theorem reached_model_read_only {h s} (reach : Reached installed h s)
    (files : ∀ e ∈ h, OnlyModelFile e) : modelReadOnly s.external := by
  cases reach with
  | boot _ loaded =>
    intro md found
    rw [(boot_files loaded).1] at found
    change none = some md at found
    contradiction
  | @snoc pre before d after es _ _ =>
    exact fun md found => ((files ⟨before,d,s,es⟩ (by simp)).2.2.2.1 md found).2.1

theorem removePrivileges_0444 (md : FileMetadata) (cred : Credentials) (mode : md.mode = 0o444) :
    md.removePrivileges cred = md := by
  unfold FileMetadata.removePrivileges
  split
  · rfl
  · split
    · have same : md.mode &&& ~~~(FileMode.S_ISUID ||| FileMode.S_ISGID) = md.mode := by
        rw [mode]; decide
      dsimp only
      rw [same]
    · have same : md.mode &&& ~~~(FileMode.S_ISUID ||| 0) = md.mode := by
        rw [mode]; decide
      dsimp only
      rw [same]

theorem remove_file_privileges_model_lookup {k : KernelData} (readOnly : modelReadOnly k) (file cred) :
    (k.removeFilePrivileges file cred).fileSystem.metadata.get? 7 = k.fileSystem.metadata.get? 7 := by
  change (k.fileSystem.metadata.modify file (·.removePrivileges cred))[7]? = k.fileSystem.metadata[7]?
  rw [Std.TreeMap.getElem?_modify]
  split
  · rename_i equal
    obtain rfl := (Std.LawfulEqCmp.eq_of_compare equal : file = 7)
    cases found : k.fileSystem.metadata[7]? with
    | none => rfl
    | some md => exact congrArg some (removePrivileges_0444 md cred (readOnly md found))
  · rfl

end ProvableZdr.Gate.Proof.Files
