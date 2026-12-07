import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtWeights
import ProvableZdr.Gate.Proof.WriteHistory
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.MainStack
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Crypto.Messages
import ProvableZdr.Gate.Proof.Crypto.AtCall

/-! # The WEIGHTS carrier's facts from the source facts

`WeightsSiteFactsSrc` (`Src/FileAtInputs.lean`) from `Receive.weightsSiteFacts_on` with
`Q := SourceFacts`: the end state's source facts and their archive (`src_prefix`) supply every state
the carrier reads. At each such state: the live frames and the RET alignment are carried
(`src.extra.liveFrames`, `retAlignedAt_of_src`), `MachineInv` is `src.machine`, and the GCM-open
wrapper holds on the history from its setups at every prefix (`openAtCallOn_src`) and its contract
(`Crypto.gcmOpen`).

The setups are a parameter, `OpenSetupSrc`: the shape of `Crypto.LateCalls.gcmOpenAt`
(`Crypto/LateCallOfInv.lean`), which closes it as
`weightsSiteFactsSrc_of @Crypto.LateCalls.gcmOpenAt`. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.FileAt
open Spec Spec.Gate LinuxUser

/-- The GCM-open caller setups at every source with source facts (`Crypto.LateCalls.gcmOpenAt`). -/
def OpenSetupSrc : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Crypto.SetupAt Crypto.openOp h

/-- The GCM-open wrapper on a history with source facts: its setups at every prefix and its
contract. -/
theorem openAtCallOn_src (openAt : OpenSetupSrc) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : Crypto.AtCallOn h Crypto.openOp := by
  refine ⟨fun {pre rest} cut => ?_, Crypto.gcmOpen⟩
  cases rest with
  | nil =>
    simp only [List.append_nil] at cut
    subst cut
    exact @openAt _ _ _ inv src
  | cons e tail =>
    obtain ⟨prior, snapshot⟩ := inv.prefix pre.length e (by simp [cut])
    have source : Invariant installed pre e.before prior := by simpa [cut] using snapshot
    exact @openAt pre e.before prior source (Sub.Kept.src_prefix src cut)

/-- **`WeightsSiteFactsSrc`** from the GCM-open setups at the sources. -/
theorem weightsSiteFactsSrc_of (openAt : OpenSetupSrc) : WeightsSiteFactsSrc := by
  intro n entry h s w inv src lt atSite
  exact Receive.weightsSiteFacts_on (Q := SourceFacts)
    (fun invG srcG => ⟨srcG.extra.liveFrames, fun sel => retAlignedAt_of_src srcG invG sel,
      srcG.machine, openAtCallOn_src openAt invG srcG⟩)
    (fun invG srcG ltG sel pc => entry invG srcG ltG sel pc)
    inv src (fun cut => Sub.Kept.src_prefix src cut) lt atSite

end ProvableZdr.Gate.Proof.Pid1Entries.FileAt
