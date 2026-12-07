import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseEntry.Close

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open LinuxUser LinuxUserProofs Spec Composition Composition.Concrete Composition.CallLegs
open Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointEntryStages

/-- Play `b16` (length store) and `fclose`, continuing at `b17`. The
    `fclose` context is the canonical one of `B16CloseContext`; main's sentinels
    cross the nested `free` by `afterFcloseSentinels` with the pin's `FileOwner`. -/
theorem checkpointCloseEntry : LocalRules → ∀ (l : Launch) (D : Nat),
    Continues l closedEntryAt (ReaderBudget.b17 D) →
    Continues l toldEntryAt (ReaderBudget.b16 l D) :=
  FcloseEntry.closeEntry

end ProvableZdr.Llama2c.Parts.Checkpoint
