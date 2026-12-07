import ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.SampleInBuffer
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillOffset
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SampleKeep
import ProvableZdr.Gate.Proof.Pid1Prov.ForkClockSuccess
import ProvableZdr.Gate.Proof.Pid1Prov.ForkSampledAttempt
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSites
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSource
import ProvableZdr.Gate.Census.Prov.ClockConfig

/-! # `SampleInBuffer`

At PID 1's saved launch sleep under 0x403849, the clock buffer 0x447bb0 holds the active attempt's
sample `q.t`. The proof is in `KillSrc/SampleInBuffer.lean`, at states with source facts; this
module gives its Invariant-only form through `Invariant.sourceFacts`.

No premise beyond the main proof. With `KillOffset`, `sleepTimespec_of_outputSpill` leaves only the existing
`OutputSpill`. -/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup

/-- `SampleInBuffer`: at PID 1's saved sleep under 0x403849 the clock buffer holds the active
attempt's sample. -/
theorem sampleInBuffer : SleepTimespecProof.SampleInBuffer :=
  fun inv saved chain act qt => sampleInBuffer_at inv inv.sourceFacts saved chain act qt

/-- `SleepTimespec` with both premises discharged: only the existing main-proof premise
`Sub.Kept.SlotCalls.OutputSpill` (through the CONFIG word) is left. -/
theorem sleepTimespec_of_outputSpill (spill : Sub.Kept.SlotCalls.OutputSpill) :
    SleepSiteProof.SleepTimespec :=
  sleepTimespec_of_spill spill sampleInBuffer

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
