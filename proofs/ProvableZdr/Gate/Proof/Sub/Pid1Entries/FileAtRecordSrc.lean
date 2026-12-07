import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Carrier
import ProvableZdr.Gate.Proof.Machine.Extra

/-! # The model file at the record point, from the source facts

`WeightsFileAtRecord` (`Carrier.lean`) quantifies over every invariant state. Its only proof is
the level induction of `FileAtScrub.lean`, whose arms read the global history induction.
The WEIGHTS walk of the first record scrub (`ParentWeightsScrub.lean`) needs the fact only at a
record point archived in its own history, where the source facts are available. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- Source-local form of `FileAt`: at a selected visit of
the record point in a WEIGHTS phase `.weights kw keys j`, the model file is open for writing at
the offset of chunk `j`. This is `WeightsFileAtRecord` with the source facts as an extra premise. -/
def WeightsFileAtRecordSrc : Prop :=
  ∀ {h s w kw keys j}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP = 0x400b5d → (monAt installed h).session.phase = .weights kw keys j →
    Receive.ModelFileReady s (j * chunkSize 0)

end ProvableZdr.Gate.Proof.Pid1Entries
