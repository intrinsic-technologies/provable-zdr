import ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.SleepTimespec
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepSite
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRows
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

/-! # Slice C: `SleepTimespec`

At PID 1's saved launch sleep the timespec at `[rsp+0x160]` = 0x447b30 is the kill deadline. The
proof is in `KillSrc/SleepTimespec.lean`, at states with source facts; this module gives its
Invariant-only forms through the history induction's `Invariant.sourceFacts`:
`sleepBytes_holds`, `sleepTimespec_of` and `sleepOrigin`.

Premises:
* `KillOffsetAtClock`: `r15 = 499700` at 0x4036e0, from the CONFIG word 0x44e030 loaded at
  0x4036b3, proved in `KillOffset.lean` modulo the main proof's `OutputSpill`;
* `SampleInBuffer`: at the sleep the clock buffer 0x447bb0 holds the active attempt's sample,
  proved in `SampleInBuffer.lean` (from `sleepOrigin` below). -/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup
open Sub.Kept Sub.Pid1OpenSites.Launch

namespace SleepTimespecProof

end SleepTimespecProof

open SleepTimespecProof in
/-- `SleepTimespec` from the kill offset at the clock continuation and the sample in the clock
buffer at the sleep. -/
theorem sleepTimespec_of (offset : KillOffsetAtClock) (sample : SampleInBuffer) :
    SleepSiteProof.SleepTimespec :=
  fun inv saved chain act qt deadlines =>
    sleepTimespec_at (fun inv _ sel pc => offset inv sel pc)
      (fun inv _ saved chain act qt => sample inv saved chain act qt)
      inv inv.sourceFacts saved chain act qt deadlines

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
