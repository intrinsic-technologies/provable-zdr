import ProvableZdr.Gate.Contracts.Cleanup.Contents
import ProvableZdr.Gate.Proof.Files.OpenTables

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- Presence is required only once inode 7 has metadata. -/
abbrev InodeContents (fs : FileSystem) := ∀ md, fs.metadata.get? 7 = some md → (fs.contents.get? 7).isSome = true

private theorem create_consistent (fs : FileSystem) (parent name md file) (old : InodeContents fs) :
    InodeContents (fs.createRegular parent name md file) := by
  intro m present
  change (fs.metadata.insert file md).get? 7 = some m at present
  change ((fs.contents.insert file (.known 0 {})).get? 7).isSome = true
  rw [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert] at *
  split at present <;> simp_all [Std.TreeMap.get?_eq_getElem?,InodeContents]

local macro "openedSource" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.OpenReferences `ProvableZdr.Gate.Proof.Files.opened_source))

end ProvableZdr.Gate.Proof.Cleanup
