import ProvableZdr.Gate.Proof.Files.WriterFileOrigin
import ProvableZdr.Gate.Proof.Files.History
import ProvableZdr.Gate.Proof.ProcessDomain
import LinuxUserProofs.VM.FileWriteFrame

namespace ProvableZdr.Gate.Proof.Files

open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls.Files

/-- The model-file part of the forward machine invariant.

The metadata and open-description clauses are implications so the predicate
also covers the pre-creation state, and a failed creating open which has
installed the inode without installing the writer description. -/
structure File7VM (k : KernelData) (size : Nat) (pages : VM.FilePageMap) : Prop where
  layout : VM.FilePageLayout k.backing pages
  canonical : ∀ q, size ≤ q → FileContents.byte pages k.backing q = 0
  /-- PID 1's private address space does not map the model file. -/
  pid1Unmapped : ∀ sp, k.space? ⟨0⟩ = some sp →
    ∀ pair ∈ sp.mappings.toList, ∀ page,
      pair.2.kind.filePage? = some page → page.file ≠ 7
  /-- When the child is absent, no address space maps the model file. -/
  noMappings : ProcessDomain k none → VM.NoFileMappings k 7

structure File7 (k : KernelData) : Prop where
  metadata : ∀ md, k.fileSystem.metadata.get? 7 = some md → WriterMetadata md
  metadataContents : ∀ md, k.fileSystem.metadata.get? 7 = some md →
    (k.fileSystem.contents.get? 7).isSome
  ofd : ∀ id file md, k.openFiles.openFiles.get? id = some file →
    file.target = .file 7 → OpenFile.Writable file →
      k.fileSystem.metadata.get? 7 = some md → file.status = 0x8001
  limits : ∃ lim, writerLimits k = (.known true, some lim)
  vm : ∀ size pages, k.fileSystem.contents.get? 7 = some (.known size pages) →
    File7VM k size pages

/-- Transport the file-7 field when each of its four projections has been
proved for a successor state. This is the interface used by MachineInv's
decision-specific obligations. -/
theorem File7.transport {s u : KernelData} (old : File7 s)
    (metadata : ∀ md, u.fileSystem.metadata.get? 7 = some md → WriterMetadata md)
    (metadataContents : ∀ md, u.fileSystem.metadata.get? 7 = some md →
      (u.fileSystem.contents.get? 7).isSome)
    (ofd : ∀ id file md, u.openFiles.openFiles.get? id = some file →
      file.target = .file 7 → OpenFile.Writable file →
        u.fileSystem.metadata.get? 7 = some md → file.status = 0x8001)
    (limits : ∃ lim, writerLimits u = (.known true, some lim))
    (vm : ∀ size pages, u.fileSystem.contents.get? 7 = some (.known size pages) →
      File7VM u size pages) : File7 u :=
  ⟨metadata, metadataContents, ofd, limits, vm⟩

/-- The boot image has no inode seven, while the inherited writer settings are
already present in the init process. -/
theorem File7.boot {b s} (ok : BootOk installed gateElf b)
    (loaded : sBoot installed gateElf b = some s) : File7 s.external := by
  have fs := (boot_files loaded).1
  have absent := boot_model_absent b.minor
  have settings := writer_boot_settings ok loaded
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro md found
    rw [fs, absent.2.1] at found
    contradiction
  · intro md found
    rw [fs, absent.2.1] at found
    contradiction
  · intro id file md found target writable present
    rw [fs, absent.2.1] at present
    contradiction
  · obtain ⟨mapped, lim, limBoot, limProc⟩ := settings
    obtain ⟨proc, procFound, _⟩ := (boot_pid1_process loaded).1.group
    refine ⟨lim, ?_⟩
    simp only [writerLimits, mapped, procFound, Option.bind_some, limProc proc procFound]
  · intro size pages found
    rw [fs] at found
    change (bootRoot gateElf b.minor).tree.contents.get? 7 = some (.known size pages) at found
    have none : (bootRoot gateElf b.minor).tree.contents.get? 7 = none := by rfl
    rw [none] at found
    contradiction

end ProvableZdr.Gate.Proof.Files
