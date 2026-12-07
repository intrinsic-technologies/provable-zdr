import ProvableZdr.Gate.Contracts.Sink.ChildResume
import ProvableZdr.Gate.Contracts.Sink.Drain
import ProvableZdr.Gate.Contracts.Sink.ResumeEdge
import ProvableZdr.Gate.Contracts.Sink.Control
import ProvableZdr.Gate.Contracts.Sink.WrapperInstructions
import ProvableZdr.Gate.Contracts.Sink.BeforeSleepInstructions
import ProvableZdr.Gate.Contracts.Sink.BeforeWaitInstructions
import ProvableZdr.Gate.Contracts.Sink.Schedule
import LinuxUserProofs.VM.Close
import ProvableZdr.Gate.Contracts.Sink.Kill
import ProvableZdr.Gate.Contracts.Sink.ReplyCompletion
import ProvableZdr.Gate.TraceProofs.ChildSink
import ProvableZdr.Gate.Proof.FaithfulContracts
import ProvableZdr.Gate.Proof.Release

namespace ProvableZdr.Gate.Contracts.Sink
open LinuxUser ProvableZdr.Spec.Gate ProvableZdr.Gate.Proof

/-- The release's reached-state proof supplies the attempt observations for this
same trace. The output includes every returned chunk up to EOF. -/
theorem output_drain {model : Model} {b : BootInput} {tr : Trace} {i : Nat} {q : Attempt}
    {f : Frame} {bytes : ByteArray} (boot : FromBoot model b tr)
    (emission : Emission model tr i q f bytes) {run : ChildRun} {st : UInt32}
    (collected : Collected tr q run st) : q.output = jointOutput run := by
  exact output_drain_of_refinement (attempts_from_boot boot) emission collected

end ProvableZdr.Gate.Contracts.Sink
