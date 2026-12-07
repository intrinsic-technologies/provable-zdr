import ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.KillOffset
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ConfigWord
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepTimespec
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSource
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSpillHistory

/-! # `KillOffsetAtClock`

At the clock continuation 0x4036e0, `r15` is the configured kill offset 499700. The proof is in
`KillSrc/KillOffset.lean`, at states with source facts; this module gives its Invariant-only forms
through `Invariant.sourceFacts`.

Premise: `Sub.Kept.SlotCalls.OutputSpill` (explicit hypothesis), through
`ConfigWord`. -/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup
open Sub.Kept
open Sub.Kept.SlotCalls (OutputSpill)

namespace KillOffsetProof

end KillOffsetProof

open KillOffsetProof in
/-- `KillOffsetAtClock` from the output spill (through the CONFIG word). -/
theorem killOffsetAtClock_of (spill : OutputSpill) : SleepTimespecProof.KillOffsetAtClock :=
  fun inv sel pc => killOffsetAtClock_at spill inv inv.sourceFacts sel pc

/-- `SleepTimespec` with the kill offset discharged: from the output spill and the sample in the
clock buffer. -/
theorem sleepTimespec_of_spill (spill : OutputSpill) (sample : SleepTimespecProof.SampleInBuffer) :
    SleepSiteProof.SleepTimespec :=
  sleepTimespec_of (killOffsetAtClock_of spill) sample

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
