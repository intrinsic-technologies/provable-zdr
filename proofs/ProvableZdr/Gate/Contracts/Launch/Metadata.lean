import ProvableZdr.Gate.Proof.Files.History
import ProvableZdr.Gate.Contracts.Attempt.Private
import LinuxUser.Syscalls.Files.Open

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls.Files

/-- File features required by the v5.2 launch. The mount-point clause applies to regular files. -/
def launchFeatures (md : FileMetadata) : Prop :=
  md.encrypted = some false ∧ md.verity = some false ∧ md.dax = some false ∧ md.hasAcl = false

theorem boot_inode_features {h s} (reach : Reached installed h s)
    (files : ∀ e ∈ h, OnlyModelFile e) :
    (∃ md, s.external.fileSystem.metadata.get? 0 = some md ∧ launchFeatures md) ∧
    (∃ md, s.external.fileSystem.metadata.get? 5 = some md ∧ launchFeatures md ∧ md.mountPoint = false) := by
  have tok : s.external.fileSystem.metadata.get? 5 = some (metadata .regular 0o444) := by
    induction reach with
    | boot _ loaded => rw [(boot_files loaded).1]; rfl
    | @snoc hist before d after es prior step ih =>
      have same := (files ⟨before,d,after,es⟩ (by simp)).2.2.2.2.2.1 5 (by decide)
      exact same.symm.trans (ih (fun e mem => files e (List.mem_append_left _ mem)))
  exact ⟨⟨_, root_metadata_history reach files, by unfold launchFeatures; decide⟩, ⟨_, tok, by unfold launchFeatures; decide, rfl⟩⟩

set_option quotPrecheck false
local notation "CreateFile" => privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.create
local notation "CreatedMetadata" => privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.createdMetadata

end ProvableZdr.Gate.Proof.Files
