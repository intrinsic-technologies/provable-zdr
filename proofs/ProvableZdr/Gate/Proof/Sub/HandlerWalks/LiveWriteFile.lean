import ProvableZdr.Gate.Proof.Sub.HandlerWalks.LiveRead
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.MmapFrame

/-! # `write` and `writev` keep `PipeFrame`

The walks of `IoWrite`/`IoWriteFile` for `PipeFrame`. A file write changes the
file system and the backing store (`KernelData.writeFile`), then sets the offset of the
description the handler read at its start; a pipe write replaces the queue of a pipe the kernel
holds; a tty write changes the tty. -/

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks.Live
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk
open ProvableZdr.Gate.Proof.Sub.CatalogFrames ProvableZdr.Gate.Proof.KernelFrame

set_option maxRecDepth 8000

namespace PipeFrame
variable {k u : KernelData}

theorem syncFile_tables (k : KernelData) (file : FileId) :
    (k.syncFile file).pipes = k.pipes ∧ (k.syncFile file).openFiles.openFiles = k.openFiles.openFiles :=
  have h := kept_syncFile (row := ⟨true, false, false⟩) rfl k file
  ⟨h.pipes rfl, h.openFiles rfl⟩

theorem writeFile_tables (k : KernelData) (file : FileId) (pos : Nat) (bytes : List UInt8) :
    (k.writeFile file pos bytes).pipes = k.pipes ∧
      (k.writeFile file pos bytes).openFiles.openFiles = k.openFiles.openFiles := by
  unfold KernelData.writeFile
  repeat' first
    | exact ⟨rfl, rfl⟩
    | exact syncFile_tables _ _
    | split

/-- A file write, the privileges removal, then the new offset of a description the kernel holds. -/
theorem fileWrite {id : OpenFileId} {g : OpenFile} (present : k.openFiles.openFiles.get? id = some g)
    (file : FileId) (pos : Nat) (bytes : List UInt8) (cred : Credentials) (offset : Nat) :
    PipeFrame k (((k.writeFile file pos bytes).removeFilePrivileges file cred).setOpenFileOffset id g
      offset) := by
  obtain ⟨p, o⟩ := writeFile_tables k file pos bytes
  refine (same (u := (k.writeFile file pos bytes).removeFilePrivileges file cred) p o).trans
    (setOpenFileOffset ?_ offset)
  change (k.writeFile file pos bytes).openFiles.openFiles.get? id = some g
  rw [o]; exact present

theorem fileWriteNoOffset (k : KernelData) (file : FileId) (pos : Nat) (bytes : List UInt8)
    (cred : Credentials) : PipeFrame k ((k.writeFile file pos bytes).removeFilePrivileges file cred) :=
  have t := writeFile_tables k file pos bytes
  same t.1 t.2

end PipeFrame

/-! ## The file effects -/

theorem pf_writeEffect {kernel : KernelData} {table : FileTable}
    (c : Files.Write.FileTarget.Context kernel table) (choice : Files.Write.FileTarget.Choice kernel c) :
    PipeFrame kernel (Files.Write.effect kernel (.file c) choice).kernel := by
  have present := c.openFilePresent
  cases choice with
  | failedBeforeTransfer f =>
    show PipeFrame kernel (if _ then _ else _ : KernelData)
    split
    · exact PipeFrame.same
    · exact PipeFrame.refl _
  | transferred s =>
    show PipeFrame kernel (if _ then _ else _ : LinuxUser.Syscalls.Effect).kernel
    split
    · exact PipeFrame.refl _
    · exact PipeFrame.fileWrite present _ _ _ _ _
  | stoppedDuringTransfer s =>
    show PipeFrame kernel (if _ then _ else _ : LinuxUser.Syscalls.Effect).kernel
    split
    · exact PipeFrame.fileWriteNoOffset _ _ _ _ _
    · exact PipeFrame.fileWrite present _ _ _ _ _

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show PipeFrame _ _); with_reducible exact pf_writeEffect _ _))

theorem pf_writevEffect {kernel : KernelData} {table : FileTable}
    (c : Files.Writev.FileTarget.Context kernel table)
    (choice : Files.Writev.Choice kernel (.file c)) :
    PipeFrame kernel (Files.Writev.effect kernel (.file c) choice).kernel := by
  have present := c.openFilePresent
  cases choice with
  | failedBeforeTransfer f =>
    show PipeFrame kernel (if _ then _ else _ : KernelData)
    split
    · exact PipeFrame.same
    · exact PipeFrame.refl _
  | transferred s =>
    show PipeFrame kernel (if _ then _ else _ : LinuxUser.Syscalls.Effect).kernel
    split
    · exact PipeFrame.refl _
    · exact PipeFrame.fileWrite present _ _ _ _ _
  | stoppedDuringTransfer s =>
    show PipeFrame kernel (if _ then _ else _ : LinuxUser.Syscalls.Effect).kernel
    split
    · exact PipeFrame.fileWriteNoOffset _ _ _ _ _
    · exact PipeFrame.fileWrite present _ _ _ _ _

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show PipeFrame _ _); with_reducible exact pf_writevEffect _ _))

end ProvableZdr.Gate.Proof.Sub.HandlerWalks.Live
