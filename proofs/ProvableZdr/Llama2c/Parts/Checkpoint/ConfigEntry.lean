import ProvableZdr.Llama2c.Parts.Checkpoint.ConfigEntry.Header

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open LinuxUser LinuxUserProofs Spec Composition Composition.Concrete Composition.CallLegs
open Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointEntryStages

/-- Play the magic, version and config `fread`s (`b2`..`b9`), continuing
    at the classifier `fread` or at `b24` (short count, FILE window consumed). -/
theorem checkpointConfigEntry : LocalRules → ∀ (l : Launch) (D : Nat),
    Continues l (headerEntryAt .classifier) (ReaderBudget.fread4 l D) →
    Continues l (diagnosticAt 24) D →
    Continues l (headerEntryAt .magic) (ReaderBudget.fread1 l D) :=
  ConfigEntry.entry

end ProvableZdr.Llama2c.Parts.Checkpoint
