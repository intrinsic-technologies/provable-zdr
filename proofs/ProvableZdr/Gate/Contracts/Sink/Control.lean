import ProvableZdr.Gate.Contracts.Sink.Drain
import ProvableZdr.Gate.Contracts.Sink.Syscall
import ProvableZdr.Gate.Proof.Release

namespace ProvableZdr.Gate.Contracts.Sink
open X86 X86.UserProcess LinuxUser LinuxUserProofs ProvableZdr.Spec ProvableZdr.Spec.Gate ProvableZdr.Gate.Proof

theorem attempts_from_boot {model : Model} {b : BootInput} {tr : Trace}
    (boot : FromBoot model b tr) : AttemptRefinement model tr :=
  boot.attemptRefinement

end ProvableZdr.Gate.Contracts.Sink
