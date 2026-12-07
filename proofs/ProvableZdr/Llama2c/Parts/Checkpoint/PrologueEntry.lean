import ProvableZdr.Llama2c.Parts.Checkpoint.PrologueSites.Play
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointEntryStages

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open LinuxUser LinuxUserProofs Spec Composition Composition.Concrete Composition.CallLegs
open Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointEntryStages

/-- Reader prologue: from a reached `.checkpoint` cut, play `b0` through
    the CALL into `fopen` (as in `checkpointPrologueSites`), and continue from the `fopen` entry.
    Produces the entry state and thread at the cut. -/
theorem checkpointPrologueEntry : LocalRules → ∀ (l : Launch) (D : Nat),
    Continues l fopenEntryAt (ReaderBudget.fopen l D) →
    ∀ ds H, CutState l .checkpoint ds H → Here Concrete.carry l .checkpoint (atPrefix l ds) →
      (Ladder.trace P l.initial ds).ending = .exhausted →
      ∃ x t, cutAt l ds x t ∧ ReaderGame l (ReaderBudget.row l D) x :=
  fun rules l D next _ _ cut here ex => PrologueSites.prologueEntry rules l D next cut here ex

end ProvableZdr.Llama2c.Parts.Checkpoint
