import ProvableZdr.Gate.Contracts.Launch.Metadata
import LinuxUser.Syscalls.Files.Write.Targets

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls.Files

/-- The fields required of inode 7 whenever it exists. -/
def modelFeatures (k : KernelData) : Prop :=
  ∀ md, k.fileSystem.metadata.get? 7 = some md → (launchFeatures md ∧ md.mountPoint = false) ∧ md.readOnlyMount = false

theorem boot_model_features {b s} (loaded : sBoot installed gateElf b = some s) :
    modelFeatures s.external := by
  intro md present
  rw [(boot_files loaded).1] at present
  change none = some md at present
  contradiction

theorem modelFeatures_of_table {k u : KernelData} (old : modelFeatures k)
    (same : u.fileSystem.metadata = k.fileSystem.metadata) : modelFeatures u :=
  fun md found => old md (same ▸ found)

private theorem fill_metadata (k : KernelData) (file indices) :
    (k.fillHoles file indices).fileSystem.metadata = k.fileSystem.metadata := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun u : KernelData => u.fileSystem.metadata = k.fileSystem.metadata) indices _ (b := k) rfl
  intro u ih _ _
  repeat' first | exact ih | split

private theorem sync_metadata (k : KernelData) (file) : (k.syncFile file).fileSystem.metadata = k.fileSystem.metadata := by
  unfold KernelData.syncFile
  dsimp only
  split <;> try rfl
  split <;> exact fill_metadata _ _ _

theorem write_model_features {k : KernelData} (old : modelFeatures k) (file pos data) :
    modelFeatures (k.writeFile file pos data) := by
  apply modelFeatures_of_table old
  unfold KernelData.writeFile
  dsimp only
  repeat' first | rfl | exact sync_metadata _ _ | split

theorem truncate_contents_model_features {k : KernelData} (old : modelFeatures k) (file size) :
    modelFeatures (k.truncateFileContents file size) := by
  apply modelFeatures_of_table old
  unfold KernelData.truncateFileContents
  split <;> first | rfl | exact sync_metadata _ _

theorem remove_privileges_model_features {k : KernelData} (old : modelFeatures k) (file cred) :
    modelFeatures (k.removeFilePrivileges file cred) := by
  intro md lookup
  change (k.fileSystem.metadata.modify file (·.removePrivileges cred))[7]? = some md at lookup
  rw [Std.TreeMap.getElem?_modify] at lookup
  split at lookup
  · rename_i equal
    obtain rfl := (Std.LawfulEqCmp.eq_of_compare equal : file = 7)
    obtain ⟨prior, found, rfl⟩ := Option.map_eq_some_iff.mp lookup
    have kept := old prior found
    unfold FileMetadata.removePrivileges
    split <;> exact kept
  · exact old md lookup

theorem truncate_model_features {k : KernelData} (old : modelFeatures k) (file size cred) :
    modelFeatures (k.truncateFile file size cred) := by
  unfold KernelData.truncateFile
  split
  · exact old
  · exact remove_privileges_model_features (truncate_contents_model_features old file size) file cred

set_option quotPrecheck false
local notation "CreateFile" => privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.create
local notation "CreatedMetadata" => privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.createdMetadata

expose_eqn LinuxUser.Syscalls.Files.Write.Targets LinuxUser.Syscalls.Files.Write.FileTarget.effect as file_write_eq
expose_eqn LinuxUser.Syscalls.Files.Write.Targets LinuxUser.Syscalls.Files.Write.TtyTarget.effect as tty_write_eq
expose_eqn LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.truncateOnOpen as truncate_on_open_eq

/-- A write may remove privileges on failure, write a partial prefix, or advance
the shared file offset. All three updates retain the v5.2 launch fields. -/
theorem write_effect_model_features {k : KernelData} {table : FileTable} (old : modelFeatures k)
    (context : Write.Context k table) (choice : Write.Choice k context) :
    modelFeatures (Write.effect k context choice).kernel := by
  cases context with
  | file ctx =>
    cases choice <;> simp only [Write.effect, file_write_eq]
    all_goals repeat' split
    all_goals first
      | exact old
      | exact remove_privileges_model_features old _ _
      | exact remove_privileges_model_features (write_model_features old _ _ _) _ _
  | tty ctx =>
    cases choice <;> simp only [Write.effect, tty_write_eq]
    all_goals repeat' split
    all_goals exact old

private theorem after_create {k : KernelData} (old : modelFeatures k) (rs parent name md request inode) :
    modelFeatures (CreateFile k rs parent name md request inode).2 := by
  intro m found
  change (k.fileSystem.metadata.insert k.freshFile (CreatedMetadata rs request md inode))[7]? = some m at found
  rw [Std.TreeMap.getElem?_insert] at found
  split at found
  · cases found
    exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩
  · exact old _ found

private theorem open_device_kernel {k : KernelData} {file dev driver result}
    (ok : k.openDevice file dev = .ok (driver, result)) : result = k := by
  unfold KernelData.openDevice at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i registered _
  cases registered <;> simp only [Driver.open] at ok
  all_goals repeat' first | contradiction | (cases ok; rfl) | split at ok

private theorem open_target_kernel {k req file md target next}
    (got : Open.openTarget k req file md = .ok (target,next)) : next = k := by
  unfold Open.openTarget at got
  split at got
  · exact (congrArg Prod.snd (Except.ok.inj got)).symm
  · cases kind : md.kind <;> simp only [kind] at got <;>
      first | exact (congrArg Prod.snd (Except.ok.inj got)).symm | contradiction | skip
    rename_i dev
    -- lean-x86: `openDevice` takes no flags; `openTarget` maps its driver file.
    cases d : k.openDevice file dev with
    | error err => rw [d] at got; contradiction
    | ok pair =>
      obtain ⟨driver,result⟩ := pair
      rw [d] at got
      obtain ⟨-,rfl⟩ := Prod.mk.inj (Except.ok.inj got)
      exact open_device_kernel d

/-- All open outcomes preserve the launch fields, including a failed open which
has already created the inode or truncated its contents. -/
theorem open_model_features {k rs req} (old : modelFeatures k) (choice : Open.Choice k rs req) :
    modelFeatures (Open.effect k rs req choice).kernel := by
  cases choice with
  | openedExisting _ _ _ file md _ _ target next got =>
    obtain rfl := open_target_kernel got
    simp only [Open.effect]
    rw [truncate_on_open_eq]
    split <;> first | exact old | exact truncate_model_features old file 0 rs.credentials
  | created => exact after_create old _ _ _ _ _ _
  | failed _ why =>
    cases why <;> try exact old
    case createdAfterLookup => exact after_create old _ _ _ _ _ _
    case truncation st => cases st <;> first | exact old | exact truncate_contents_model_features old _ _

end ProvableZdr.Gate.Proof.Files
