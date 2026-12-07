import ProvableZdr.Gate.Census.Prov.Facts
import ProvableZdr.Gate.Proof.Machine.Extra

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser Census.Prov

theorem retAligned_of_source {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) : RetAlignedAt h s :=
  (privconst% ProvableZdr.Gate.Census.StackAligned ProvableZdr.Gate.Proof.Census.retAligned_of_stackAndSwitch)
    src.extra.stack.toSS inv on

end ProvableZdr.Gate.Proof.Pid1Prov
