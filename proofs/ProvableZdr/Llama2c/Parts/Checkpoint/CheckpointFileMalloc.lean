import ProvableZdr.Llama2c.Parts.Checkpoint.CheckpointFileMalloc.FileMalloc
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHandoffs

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open X86.Machine LinuxUser.Syscalls Spec.Llama2c Img Musl.Stdio Musl.Stdio.Interior Llama2c.Calls
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.FileReader Llama2c.ReadCheckpoint.CheckpointClosure
open Mallocng.ScratchDepth Mallocng.ScratchDepth.Interior Llama2c.ReadCheckpoint.CheckpointHandoffs
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations (ReaderFrame ReaderPhase)

/-- Construct FileMalloc and its b16 close site at the reached checkpoint. -/
theorem checkpointFileMalloc :
  ∀ (l : Launch)
    (room : HeapRoom Concrete.accounts l)
    (words : ShutdownWords l)
    (device : PipeDevice l)
    (sites : ∀ ds, SiteBoundary l .checkpoint ds → (Ladder.trace P l.initial ds).ending = .exhausted → SitesFrom l .weights ds),
  ∀ ds H, CutState l .checkpoint ds H →
      Here Concrete.carry l .checkpoint (atPrefix l ds) →
      ∃ p : FileReader.FileMalloc l, B16CloseSite l p := by
  intro l room words device sites ds H cut here
  obtain ⟨p, _, closeSite⟩ := CheckpointFileMalloc.checkpointFileMallocExists cut here
  exact ⟨p, closeSite⟩

end ProvableZdr.Llama2c.Parts.Checkpoint
