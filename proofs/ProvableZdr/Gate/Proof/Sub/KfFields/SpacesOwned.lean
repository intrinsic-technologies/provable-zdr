import ProvableZdr.Gate.Proof.Sub.KfFields.SpacesOwnedSrc
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

/-! # Every resident page of every address space of a reached state is allocated

The carried ownership and the bound at a state with source facts are in `SpacesOwnedSrc.lean`;
this file reads the source facts off the history induction. -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.Spaces
open Spec Spec.Gate LinuxUser LinuxUserProofs Fields.File7

/-- Every resident page of every address space of a reached state lies below the backing
cursor. This supplies `Pid1Entries.FileAt.CreateSpacesAllocated` from its target invariant. -/
theorem spaces_pages_below {h s w} (inv : Invariant installed h s w) :
    ∀ sid sp, s.external.space? sid = some sp → ∀ a p, VM.backingPage sp a = some p →
      p < s.external.backing.nextPage :=
  spaces_pages_below_of_source inv inv.sourceFacts

end ProvableZdr.Gate.Proof.Sub.KfFields.Spaces
