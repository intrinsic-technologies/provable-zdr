import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHandoffs

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSuffix

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open X86.Machine LinuxUser.Syscalls Spec.Llama2c Img Musl.Stdio Musl.Stdio.Interior Llama2c.Calls
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.FileReader Llama2c.ReadCheckpoint.CheckpointClosure
open Mallocng.ScratchDepth Mallocng.ScratchDepth.Interior Llama2c.ReadCheckpoint.CheckpointHandoffs
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations (ReaderFrame ReaderPhase)

/-- Compute the framed-entry suffix from the chosen handoff budgets. -/
noncomputable def framedSuffix :
  ∀ (l : Launch)
    (room : HeapRoom Concrete.accounts l)
    (words : ShutdownWords l)
    (device : PipeDevice l)
    (sites : ∀ ds, SiteBoundary l .checkpoint ds → (Ladder.trace P l.initial ds).ending = .exhausted → SitesFrom l .weights ds),
  CheckpointReadHandoffs l room words device → Nat :=
  fun l _ _ _ _ h => CheckpointReadObligations.readerSuffix l h.diagOrdBudget

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSuffix
